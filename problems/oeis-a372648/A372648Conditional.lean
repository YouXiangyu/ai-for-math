import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Every entry of OEIS A372648 exists assuming Dickson's prime-tuples conjecture

For each n ≥ 1, choose a prime p different from the first n primes such that p
plus each of the first n−1 nonempty primorials is prime and p plus the nth
primorial is composite. The proof gives a positive index k with A237196(k) = n.

The definitions of prime, Q and A237196 below are reproduced from the Left to
Solve statement by Sudharsan Rajendiran. Its exclusion of prime(k) from each
product is handled by `product_agrees`. The last theorem assumes Dickson's
conjecture explicitly. Only the local-solubility theorem is unconditional.

* OEIS entry: https://oeis.org/A372648
* Counting sequence: https://oeis.org/A237196
* Official target: https://lefttosolve.com/p/oeis-a372648
* Local Lean proof: YouXiangyu, assisted by Codex (GPT-6.2 Astra).
-/

namespace OMA.S_oeis_a372648

/-- The `k`-th prime, 1-indexed. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The product of the first `j` primes other than `prime k`. -/
noncomputable def Q (k j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, Nat.nth (fun p => p.Prime ∧ p ≠ prime k) i

/-- A237196(k): the least `j >= 1` with `Q k j + prime k` composite. -/
noncomputable def A237196 (k : ℕ) : ℕ := sInf {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime}

end OMA.S_oeis_a372648

namespace OMA.R_oeis_a372648_R2

open OMA.S_oeis_a372648

/-- Local solvability of the prime conditions with the last sum forced composite. -/
def H1 : Prop :=
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  let admissible (n q : ℕ) : Prop :=
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j
  ∀ n : ℕ, 0 < n → ∃ q : ℕ, q.Prime ∧ primeProduct n < q ∧ admissible n q

/-- The prime-tuples assertion needed for these specific admissible progressions. -/
def H2 : Prop :=
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  let admissible (n q : ℕ) : Prop :=
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j
  ∀ n q : ℕ, 0 < n → q.Prime → primeProduct n < q → admissible n q →
    ∀ B : ℕ, ∃ t ≥ B, ∀ j < n, (start n q t + offset j).Prime

section

private theorem skip_larger_prime {i k : ℕ} (hi : Nat.nth Nat.Prime i < prime k) :
    Nat.nth (fun p => p.Prime ∧ p ≠ prime k) i = Nat.nth Nat.Prime i := by
  let u := Nat.nth Nat.Prime i
  have hu : u.Prime := Nat.prime_nth_prime i
  have hcount : Nat.count (fun p => p.Prime ∧ p ≠ prime k) u = i := by
    have heq : (Finset.range u).filter (fun p => p.Prime ∧ p ≠ prime k) =
        (Finset.range u).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hp, h, _⟩
        exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, h, (hp.trans hi).ne⟩
    rw [Nat.count_eq_card_filter_range, heq, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simpa only [hcount] using
    (Nat.nth_count (p := fun v : ℕ => v.Prime ∧ v ≠ prime k) (n := u) ⟨hu, hi.ne⟩)

private theorem product_agrees {n k j : ℕ} (large : Nat.nth Nat.Prime n < prime k)
    (hj : j ≤ n) : Q k j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
  unfold Q
  apply Finset.prod_congr rfl
  intro i hi
  apply skip_larger_prime
  exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime)
    ((Finset.mem_range.mp hi).le.trans hj)).trans_lt large

theorem main : H1 → H2 → (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n) := by
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  intro hlocal hprimes n hn
  obtain ⟨q, hq, hqn, had⟩ := hlocal n hn
  change primeProduct n < q at hqn
  obtain ⟨t, ht, htprime⟩ := hprimes n q hn hq hqn had (Nat.nth Nat.Prime n + q + 1)
  let p := start n q t
  have hP : p.Prime := by simpa [p, offset] using htprime 0 hn
  have hbound : t ≤ p := by
    dsimp [p, start]
    have := Nat.le_mul_of_pos_left t hq.pos
    omega
  let k := Nat.count Nat.Prime p + 1
  have hk : prime k = p := by simp [prime, k, Nat.nth_count hP]
  have hlarge : Nat.nth Nat.Prime n < prime k := by rw [hk]; omega
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  unfold A237196
  have hlast : ¬(Q k n + prime k).Prime := by
    rw [product_agrees hlarge le_rfl, hk]
    have heq : primeProduct n + p = q * (t + 1) := by
      dsimp [p, start]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq]
    apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right q (t+1)) hq.two_le
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < t+1 by omega) hq.pos
  have hmember : n ∈ {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime} := ⟨hn, hlast⟩
  apply le_antisymm (Nat.sInf_le hmember)
  apply le_csInf ⟨n, hmember⟩
  rintro j ⟨hjpos, hbad⟩
  by_contra! hj
  apply hbad
  rw [product_agrees hlarge hj.le, hk, Nat.add_comm]
  simpa [p, offset, show j ≠ 0 by omega] using htprime j hj

end

end OMA.R_oeis_a372648_R2

namespace A372648Local

open OMA.R_oeis_a372648_R2

noncomputable def primeProduct (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

noncomputable def offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j

noncomputable def start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)

/-- No prime obstructs all choices of the parameter. -/
def Admissible (n q : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j


private theorem positive_product (n : ℕ) : 0 < primeProduct n :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

private theorem increasing_product : StrictMono primeProduct := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [show primeProduct (j+1) = primeProduct j * Nat.nth Nat.Prime j by
    simp [primeProduct, Finset.prod_range_succ]]
  exact lt_mul_of_one_lt_right (positive_product _) (Nat.prime_nth_prime _).one_lt

private theorem offset_lt {j n : ℕ} (hj : j < n) : offset j < primeProduct n := by
  by_cases hz : j = 0
  · simpa [offset, hz] using positive_product n
  · simpa [offset, hz] using increasing_product hj

private theorem offset_zero_mod {r j : ℕ} (hr : r.Prime) (hj : Nat.count Nat.Prime r < j) :
    (offset j : ZMod r) = 0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  rw [offset, if_neg (show j ≠ 0 by omega), primeProduct]
  simpa only [Nat.nth_count hr] using
    (Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hj))

private theorem local_at (n q : ℕ) (hq : q.Prime) (hqn : primeProduct n < q) :
    Admissible n q := by
  intro r hr
  by_cases heq : r = q
  · subst r
    refine ⟨0, ?_⟩
    intro j hj
    have hoff := offset_lt hj
    have hpos : 0 < start n q 0 + offset j := by simp only [start, Nat.mul_zero, Nat.zero_add]; omega
    have hsmall : start n q 0 + offset j < q := by simp only [start, Nat.mul_zero, Nat.zero_add]; omega
    exact fun hd => (Nat.le_of_dvd hpos hd).not_gt hsmall
  · let : Fact r.Prime := ⟨hr⟩
    let bad : Finset (ZMod r) :=
      (Finset.range (Nat.count Nat.Prime r + 1)).image (fun j => -(offset j : ZMod r))
    have hsmall : Nat.count Nat.Prime r + 2 ≤ r := by
      simpa only [Nat.nth_count hr] using Nat.add_two_le_nth_prime (Nat.count Nat.Prime r)
    have hcard : bad.card < Fintype.card (ZMod r) := by
      rw [ZMod.card]
      have hle : bad.card ≤ (Finset.range (Nat.count Nat.Prime r + 1)).card := Finset.card_image_le
      rw [Finset.card_range] at hle
      omega
    obtain ⟨u,hu⟩ : ∃ u : ZMod r, u ∉ bad := by
      by_contra! h
      have he : bad = Finset.univ := Finset.eq_univ_of_forall h
      rw [he, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    have hqz : (q : ZMod r) ≠ 0 := by
      intro h
      exact heq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
    let t : ZMod r := (u - ((q - primeProduct n : ℕ) : ZMod r)) / (q : ZMod r)
    have ht : (start n q t.val : ZMod r) = u := by
      simp only [start, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      dsimp [t]
      field_simp
      ring
    refine ⟨t.val, ?_⟩
    intro j _ hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, ht] at hz
    have hneg : u = -(offset j : ZMod r) := eq_neg_of_add_eq_zero_left hz
    apply hu
    change u ∈ (Finset.range (Nat.count Nat.Prime r + 1)).image _
    by_cases hle : j ≤ Nat.count Nat.Prime r
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hneg.symm⟩
    · have hzero := offset_zero_mod hr (show Nat.count Nat.Prime r < j by omega)
      rw [hzero, neg_zero] at hneg
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [offset,hneg]⟩

theorem local_solubility : H1 := by
  intro n _
  change ∃ q : ℕ, q.Prime ∧ primeProduct n < q ∧ Admissible n q
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (primeProduct n + 1)
  exact ⟨q, hq, by omega, local_at n q hq (by omega)⟩

end A372648Local


namespace A372648Conditional

open OMA.R_oeis_a372648_R2 A372648Local

/-- Dickson's prime-tuples conjecture for arbitrary finite families of affine
linear forms with positive slopes. -/
def DicksonLinear : Prop :=
  ∀ k : ℕ, ∀ a b : Fin k → ℕ,
    (∀ i, 0 < a i) →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ i, ¬ r ∣ a i * t + b i) →
    ∀ B : ℕ, ∃ t ≥ B, ∀ i, (a i * t + b i).Prime

theorem prime_tuples_of_dickson (hd : DicksonLinear) : H2 := by
  intro n q _ hq _ had B
  change Admissible n q at had
  change ∃ t ≥ B, ∀ j < n, (start n q t + offset j).Prime
  let b : Fin n → ℕ := fun i => (q - primeProduct n) + offset i
  have localCondition : ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ i : Fin n, ¬r ∣ q * t + b i := by
    intro r hr
    obtain ⟨t, ht⟩ := had r hr
    exact ⟨t, fun i => by simpa [b, start, Nat.add_assoc] using ht i i.isLt⟩
  obtain ⟨t, ht, hp⟩ := hd n (fun _ => q) b (fun _ => hq.pos) localCondition B
  refine ⟨t, ht, ?_⟩
  intro j hj
  simpa [b, start, Nat.add_assoc] using hp ⟨j,hj⟩

/-- The conditional implication stated in the OEIS source. -/
theorem all_indices_of_dickson (hd : DicksonLinear) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a372648.A237196 k = n :=
  OMA.R_oeis_a372648_R2.main A372648Local.local_solubility (prime_tuples_of_dickson hd)

end A372648Conditional

#print axioms A372648Conditional.all_indices_of_dickson
