import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral descent of the n-independent conic in the quartic pencil. -/
namespace NakaoDescent

def h (s t : ℤ) := t^2 + 2*s*t - s^2
def m (s t : ℤ) := s*t*h s t
def det (s t : ℤ) := 2*(t-s)*(t+s)^3
def Q (s t v w y : ℤ) :=
  t*(t-s)*v^2 - s*(t+s)*w^2 + h s t*y^2
def X (s t v w y : ℤ) :=
  (t+s)*(t*(t-s)*v - s*(t+s)*w + h s t*y)
def Y (s t v w y : ℤ) :=
  t*(t+3*s)*((t-s)*(v-y)) + s*(s-t)*((t+s)*(w-y))
def Z (s t v w y : ℤ) := (t-s)*(v-y) - (t+s)*(w-y)

def b0 (s t b c : ℤ) := b - t*(t+3*s)*c
def a0 (s t b c : ℤ) := b0 s t b c + (t+s)^2*c
def liftY (s t a b c : ℤ) := (t+s)*a - t*a0 s t b c + s*b0 s t b c
def liftV (s t a b c : ℤ) := liftY s t a b c + 2*(t+s)*a0 s t b c
def liftW (s t a b c : ℤ) := liftY s t a b c + 2*(t-s)*b0 s t b c

theorem norm_identity (s t v w y : ℤ) :
    det s t * Q s t v w y =
    X s t v w y ^ 2 + Y s t v w y ^ 2 - 2 * m s t * Z s t v w y ^ 2 := by
  unfold det Q X Y Z m h
  ring

theorem lift_after_project (s t v w y : ℤ) :
    let a := X s t v w y
    let b := Y s t v w y
    let c := Z s t v w y
    liftV s t a b c = det s t * v ∧
    liftW s t a b c = det s t * w ∧
    liftY s t a b c = det s t * y := by
  simp only [liftV, liftW, liftY, b0, a0, X, Y, Z, det, h]
  exact ⟨by ring, by ring, by ring⟩

theorem project_after_lift (s t a b c : ℤ) :
    let v := liftV s t a b c
    let w := liftW s t a b c
    let y := liftY s t a b c
    X s t v w y = det s t * a ∧
    Y s t v w y = det s t * b ∧
    Z s t v w y = det s t * c := by
  simp only [X, Y, Z, liftV, liftW, liftY, a0, b0, det, h]
  exact ⟨by ring, by ring, by ring⟩

private theorem remove_square {z c a b : ℤ} (hz : 0 < z) (hc : c ≠ 0)
    (he : z * c^2 = a^2 + b^2) :
    ∃ i j : ℕ, z.natAbs = i^2 + j^2 := by
  have hz' : (z.natAbs : ℤ) = z := by rw [Int.natCast_natAbs, abs_of_pos hz]
  have he' : z.natAbs * c.natAbs^2 = a.natAbs^2 + b.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natAbs_pow_two, hz']
    exact he
  have hz₀ : z.natAbs ≠ 0 := by omega
  have hc₀ : c.natAbs ≠ 0 := by omega
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h4
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hq' := Nat.primeFactors_mono (dvd_mul_right z.natAbs (c.natAbs^2))
    (mul_ne_zero hz₀ (pow_ne_zero 2 hc₀)) hq
  have H := Nat.eq_sq_add_sq_iff.mp ⟨_, _, he'⟩ q hq' h4
  rw [padicValNat.mul hz₀ (pow_ne_zero 2 hc₀), padicValNat.pow] at H
  rw [even_iff_two_dvd] at H ⊢
  omega

theorem conic_iff {s t : ℤ} (hd : det s t ≠ 0) (hm : 0 < m s t) :
    (∃ v w y : ℤ, (v ≠ 0 ∨ w ≠ 0 ∨ y ≠ 0) ∧ Q s t v w y = 0) ↔
    (∃ i j : ℕ, (m s t).natAbs = i^2 + j^2) := by
  constructor
  · rintro ⟨v,w,y,hn,hq⟩
    have h0 := norm_identity s t v w y
    rw [hq, mul_zero] at h0
    have hc : Z s t v w y ≠ 0 := by
      intro hc
      rw [hc] at h0
      have ha : X s t v w y = 0 := by nlinarith [sq_nonneg (Y s t v w y)]
      have hb : Y s t v w y = 0 := by nlinarith [sq_nonneg (X s t v w y)]
      have h1 := lift_after_project s t v w y
      simp only [ha,hb,hc,liftV,liftW,liftY,a0,b0,mul_zero,sub_zero,add_zero] at h1
      exact hn.elim (fun hv => mul_ne_zero hd hv h1.1.symm)
        (fun hwy => hwy.elim (fun hw => mul_ne_zero hd hw h1.2.1.symm)
          (fun hy => mul_ne_zero hd hy h1.2.2.symm))
    apply remove_square hm (mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) hc)
      (a := X s t v w y + Y s t v w y) (b := X s t v w y - Y s t v w y)
    linear_combination 2*h0
  · rintro ⟨i,j,he⟩
    have he' : m s t = (i : ℤ)^2 + (j : ℤ)^2 := by
      rw [← abs_of_pos hm, ← Int.natCast_natAbs, he]
      simp only [Int.natCast_add, Int.natCast_pow]
    let a : ℤ := (i : ℤ) + j
    let b : ℤ := (i : ℤ) - j
    let v := liftV s t a b 1
    let w := liftW s t a b 1
    let y := liftY s t a b 1
    obtain ⟨hx,hy,hz⟩ := project_after_lift s t a b 1
    refine ⟨v,w,y,?_,?_⟩
    · by_contra! H
      change Z s t v w y = _ at hz
      simp only [H.1,H.2.1,H.2.2,Z,sub_zero,mul_zero,mul_one] at hz
      exact hd hz.symm
    · apply mul_left_cancel₀ hd
      rw [mul_zero, norm_identity]
      change X s t v w y = _ at hx
      change Y s t v w y = _ at hy
      change Z s t v w y = _ at hz
      rw [hx, hy, hz, he']
      dsimp [a,b]
      ring


theorem prime_criterion {s t : ℤ} (hd : det s t ≠ 0) (hm : 0 < m s t) :
    (∃ v w y : ℤ, (v ≠ 0 ∨ w ≠ 0 ∨ y ≠ 0) ∧ Q s t v w y = 0) ↔
    ∀ p ∈ (m s t).natAbs.primeFactors, p % 4 = 3 →
      Even (padicValNat p (m s t).natAbs) :=
  (conic_iff hd hm).trans Nat.eq_sq_add_sq_iff

theorem original_conic (s t x y z : ℤ) :
    Q s t (x+z) (x-z) y =
    ((s+t)^2-2*s^2)*y^2 -
      ((-(s+t)^2+4*(s+t)*s-2*s^2)*(x^2+z^2) -
       2*((s+t)^2-2*(s+t)*s+2*s^2)*x*z) := by
  unfold Q h
  ring

end NakaoDescent
