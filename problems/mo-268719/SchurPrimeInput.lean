import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Polynomial input for the split-prime argument

Schur's elementary proof gives prime divisors exceeding any chosen bound.
When the polynomial and its derivative satisfy an integral Bézout identity
with nonzero constant on the right, Hensel's lemma lifts a suitable residue
root to the p-adic integers. The passage from arbitrary number fields to the
two simultaneous embeddings in MO 268719 is left open in this Lean file.
-/

open Polynomial

namespace SplitPrimeInput

private theorem nonzero_value {F : ℤ[X]} (h : F ≠ 0) : ∃ t : ℤ, F.eval t ≠ 0 := by
  by_contra! he
  apply h
  apply Polynomial.funext
  simpa using he

private theorem avoids_signs {F : ℤ[X]} (hf : 0 < F.natDegree) (A : ℤ) :
    ∃ t : ℤ, F.eval t ≠ A ∧ F.eval t ≠ -A := by
  have hdiff (c : ℤ) : F - C c ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    simp [he] at hf
  obtain ⟨t,ht⟩ := nonzero_value (mul_ne_zero (hdiff A) (hdiff (-A)))
  simp only [eval_mul,eval_sub,eval_C,mul_ne_zero_iff,sub_ne_zero] at ht
  exact ⟨t,ht⟩

/-- Schur's theorem, with an explicit avoidance bound. -/
theorem large_prime_divisor {F : ℤ[X]} (hf : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ t : ℤ, (p : ℤ) ∣ F.eval t := by
  obtain ⟨b,hb⟩ := nonzero_value (show F ≠ 0 by rintro rfl; simp at hf)
  let A := F.eval b
  let M : ℤ := (B+3).factorial
  have hM : M ≠ 0 := by dsimp [M]; exact_mod_cast Nat.factorial_ne_zero _
  let G := F.comp (C (A*M)*X+C b)
  have hG : 0 < G.natDegree := by
    dsimp [G]
    rw [Polynomial.natDegree_comp,Polynomial.natDegree_linear (mul_ne_zero hb hM),mul_one]
    exact hf
  obtain ⟨t,hn1,hn2⟩ := avoids_signs hG A
  let y := A*M*t+b
  have hev : G.eval t = F.eval y := by simp [G,y]
  rw [hev] at hn1 hn2
  obtain ⟨c,hc⟩ := Polynomial.sub_dvd_eval_sub y b F
  let q : ℤ := 1 + M*(t*c)
  have hfactor : F.eval y = A*q := by
    dsimp [q]
    change F.eval y - A = (y-b)*c at hc
    dsimp [y] at hc ⊢
    linear_combination hc
  have hq : q.natAbs ≠ 1 := by
    intro he
    rcases Int.natAbs_eq_natAbs_iff.mp (show q.natAbs = (1:ℤ).natAbs from he) with he|he
    · exact hn1 (by simpa [he] using hfactor)
    · exact hn2 (by simpa [he] using hfactor)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq
  have hpq : (p:ℤ) ∣ q := Int.ofNat_dvd_left.mpr hd
  refine ⟨p,hp,?_,y,by rw [hfactor]; exact dvd_mul_of_dvd_right hpq A⟩
  by_contra! hle
  have hpm : (p:ℤ) ∣ M := Int.ofNat_dvd.mpr (Nat.dvd_factorial hp.pos (by omega))
  have h1 := Int.dvd_sub hpq (dvd_mul_of_dvd_left hpm (t*c))
  change (p:ℤ) ∣ (1+M*(t*c)) - M*(t*c) at h1
  have hone : (p:ℤ) ∣ 1 := by simpa using h1
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hone)


/-- A Bézout certificate for F and its derivative ensures that an arbitrarily
large prime factor furnished by Schur is a simple root, which Hensel lifts. -/
theorem padic_root_of_integral_bezout {F U V : ℤ[X]} (hf : 0 < F.natDegree)
    {D : ℤ} (hD : D ≠ 0) (hbez : U*F + V*F.derivative = C D) (B : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      B < p ∧ ∃ z : ℤ_[p], aeval z F = 0 := by
  obtain ⟨p,hp,hlarge,t,hdiv⟩ := large_prime_divisor hf (B+D.natAbs)
  let : Fact p.Prime := ⟨hp⟩
  have hder : ¬ (p:ℤ) ∣ F.derivative.eval t := by
    intro h
    have he := congrArg (Polynomial.eval t) hbez
    simp only [eval_add,eval_mul,eval_C] at he
    have hd : (p:ℤ) ∣ D := he ▸ dvd_add
      (dvd_mul_of_dvd_right hdiv (U.eval t)) (dvd_mul_of_dvd_right h (V.eval t))
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.ofNat_dvd_left.mp hd)
    omega
  let t' : ℤ_[p] := t
  have hev (G : ℤ[X]) : aeval t' G = ((G.eval t : ℤ) : ℤ_[p]) := by
    simp [Polynomial.aeval_def,t']
  have hv := (PadicInt.norm_int_lt_one_iff_dvd (p:=p) (F.eval t)).mpr hdiv
  have hvd : ‖((F.derivative.eval t : ℤ) : ℤ_[p])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    exact mt (PadicInt.norm_int_lt_one_iff_dvd (p:=p) _).mp hder
  have hh : ‖aeval t' F‖ < ‖aeval t' F.derivative‖ ^ 2 := by
    simpa only [hev,hvd,one_pow] using hv
  obtain ⟨z,hz,_⟩ := hensels_lemma hh
  exact ⟨p,hp,by omega,z,hz⟩

end SplitPrimeInput
#print axioms SplitPrimeInput.large_prime_divisor
#print axioms SplitPrimeInput.padic_root_of_integral_bezout
