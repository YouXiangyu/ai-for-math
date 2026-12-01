import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# First occurrences of the least prime concatenation witnesses

For each prime input p, consider primes q such that the decimal concatenation
of p+q and q is prime. For any bound B, there are arbitrarily large prime p
for which every prime q ≤ B fails. Consequently, if each prime p has some
witness, the least witnesses take unboundedly many values. Prepending 2 and 5
to their first-occurrence list therefore gives an injective sequence.

This proves the conditional injectivity and the unconditional exclusion
lemma. Existence for every prime input and surjectivity onto the primes
remain open.

* OEIS A375552: https://oeis.org/A375552
* OEIS A375553: https://oeis.org/A375553
* Sequence definitions: the Left to Solve formalization by @max-otc.
* Proof: YouXiangyu, assisted by Codex (GPT-6.2 Astra).
-/

namespace OMA.S_oeis_a375552

/-- Decimal concatenation of x followed by y. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- A375553 (0-indexed in n): least prime q with cat (p+q) q prime, p the n-th prime (from 0). -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime}

/-- Indices where the value of b has not appeared at an earlier index. -/
def firstIdx : Set ℕ := {n | ∀ m < n, b m ≠ b n}

/-- A375552 (0-indexed): 2, 5, then the first-appearance values of b in order. -/
noncomputable def c : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | (k + 2) => b (Nat.nth (fun n => n ∈ firstIdx) k)

end OMA.S_oeis_a375552

namespace OMA.R_oeis_a375552_R1_H1_R1

open OMA.S_oeis_a375552

/-- The remaining existence problem for the digit-concatenation search. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime

/-- One prime input can exclude all candidates up to any prescribed cutoff. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p + q) q).Prime

section

private theorem first_value (n : ℕ) : ∃ i ∈ firstIdx, b i = b n := by
  classical
  have hex : ∃ j : ℕ, b j = b n := ⟨n,rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro j hj h
  exact Nat.find_min hex hj (h.trans (Nat.find_spec hex))

private theorem avoid_end_digits {p q : ℕ} (hp : 0 < p) (h : (cat (p + q) q).Prime) :
    q ≠ 2 ∧ q ≠ 5 := by
  constructor
  · rintro rfl
    have he : cat (p+2) 2 = (p+2)*10+2 := by rfl
    rw [he] at h
    exact (Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)) h
  · rintro rfl
    have he : cat (p+5) 5 = (p+5)*10+5 := by rfl
    rw [he] at h
    exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by omega) (by decide) (by omega)) h

theorem main : H1 → H2 → Function.Injective OMA.S_oeis_a375552.c := by
  intro has excludes
  have hb (n : ℕ) : (b n).Prime ∧ (cat (Nat.nth Nat.Prime n + b n) (b n)).Prime :=
    Nat.sInf_mem (show {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime}.Nonempty
      from has n)
  have unbounded (B : ℕ) : ∃ n : ℕ, B < b n := by
    obtain ⟨p,hp,hpB⟩ := excludes B
    let n := Nat.count Nat.Prime p
    refine ⟨n, lt_of_not_ge ?_⟩
    intro hle
    apply hpB (b n) (hb n).1 hle
    simpa [n, Nat.nth_count hp] using (hb n).2
  have hInf : firstIdx.Infinite := by
    intro hfin
    obtain ⟨B,hB⟩ := (hfin.image b).bddAbove
    obtain ⟨n,hn⟩ := unbounded B
    obtain ⟨i,hi,hei⟩ := first_value n
    exact (hB ⟨i,hi,hei⟩).not_gt hn
  have hfirst : (Set.ofPred (fun i => i ∈ firstIdx)).Infinite := hInf
  have no25 (n : ℕ) : b n ≠ 2 ∧ b n ≠ 5 :=
    avoid_end_digits (Nat.prime_nth_prime _).pos (hb n).2
  have uinj : Function.Injective (fun i => b (Nat.nth (fun j => j ∈ firstIdx) i)) := by
    intro i j h
    apply (Nat.nth_strictMono hfirst).injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.nth_mem_of_infinite hfirst j) _ hlt h
    · exact (Nat.nth_mem_of_infinite hfirst i) _ hgt h.symm
  intro i j h
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  · rfl
  · norm_num [c] at h
  · exact ((no25 _).1 h.symm).elim
  · norm_num [c] at h
  · rfl
  · exact ((no25 _).2 h.symm).elim
  · exact ((no25 _).1 h).elim
  · exact ((no25 _).2 h).elim
  · exact congrArg (fun x : ℕ => x + 2) (uinj h)

end

end OMA.R_oeis_a375552_R1_H1_R1

open OMA.S_oeis_a375552

namespace A375552Local

/-- All prime candidates up to B fail simultaneously at arbitrarily large prime inputs. -/
theorem forced_composites (B X : ℕ) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p + q) q).Prime := by
  let d (q : ℕ) := cat (1 + q) q
  let M := ∏ q ∈ Finset.Icc 2 B, d q
  have hm : 0 < M := by
    apply Finset.prod_pos
    intro q hq
    have h2 := (Finset.mem_Icc.mp hq).1
    dsimp [d,cat]
    omega
  obtain ⟨p, hp, hp1, hmod⟩ := Nat.exists_prime_gt_modEq_one (X+1) hm.ne'
  refine ⟨p,hp,by omega,?_⟩
  intro q hq hqB
  have hdM : d q ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_Icc.mpr ⟨hq.two_le,hqB⟩)
  have hmatch : p ≡ 1 [MOD d q] := hmod.of_dvd hdM
  have hc : cat (p + q) q ≡ d q [MOD d q] :=
    ((hmatch.add_right q).mul_right (10 ^ (Nat.digits 10 q).length)).add_right q
  have hdvd : d q ∣ cat (p + q) q := Nat.modEq_zero_iff_dvd.mp
    (hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hd2 : 2 ≤ d q := by
    dsimp [d,cat]
    have := hq.two_le
    omega
  have hlt : d q < cat (p + q) q := by
    dsimp [d,cat]
    apply Nat.add_lt_add_right
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact Nat.not_prime_of_dvd_of_lt hdvd hd2 hlt

end A375552Local

theorem OMA.solution : OMA.R_oeis_a375552_R1_H1_R1.H2 := by
  intro B
  obtain ⟨p,hp,_,h⟩ := A375552Local.forced_composites B 0
  exact ⟨p,hp,h⟩

namespace A375552Local

/-- Positive existence at every input suffices for injectivity of the original sequence. -/
theorem injective_of_candidate_exists
    (h : ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧
      (OMA.S_oeis_a375552.cat (Nat.nth Nat.Prime n + q) q).Prime) :
    Function.Injective OMA.S_oeis_a375552.c :=
  OMA.R_oeis_a375552_R1_H1_R1.main h OMA.solution

end A375552Local

#print axioms A375552Local.forced_composites
#print axioms A375552Local.injective_of_candidate_exists
