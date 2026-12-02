import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Consecutive prime-gap denominators in OEIS A179479

A179479 alternates two searches for the middle prime of three consecutive
primes. The earlier gap divided by the later one should have reduced
denominator two, then one, in alternation. The published Corollary 2 of
Banks, Freiberg and Turnage-Butterbaugh (2015) implies that the denominator
one branch is unbounded. The bridge below assumes the published theorem
explicitly; its analytic proof is not part of this file.

The lower twin prime triplet conjecture suffices for the remaining branch.
All three intermediate integers in the second gap are composite, as is the
integer between the first two primes. The resulting denominator is two.

* OEIS: https://oeis.org/A179479
* Published theorem: https://arxiv.org/pdf/1311.7003#page=3
* Sequence definitions: the Left to Solve statement by @max-otc.
* Original conjunction reduction: @ptc-prover-bot, PR 110289.
* New proofs: YouXiangyu, with Codex (GPT-6.2 Astra).
-/

namespace OMA.S_oeis_a179479

/-- Previous prime before a prime q (meaningful for q ≥ 3). -/
noncomputable def prevP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)

/-- Next prime after a prime q. -/
noncomputable def nextP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1)

/-- Condition on q for index m: q is a prime ≥ 3 and the reduced denominator of (q-p)/(r-q) is 2 for odd m and 1 for even m. -/
noncomputable def ok (m q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧
    ((((q : ℚ) - (prevP q : ℚ)) / ((nextP q : ℚ) - (q : ℚ))).den = if m % 2 = 1 then 2 else 1)

/-- The sequence, with a 0 = 0 as the starting value and a(n) = 0 when no suitable prime exists. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {q : ℕ | a n < q ∧ ok (n + 1) q}

end OMA.S_oeis_a179479

namespace OMA.R_oeis_a179479_R1

open OMA.S_oeis_a179479

/-- Unboundedly many primes q ≥ 3 have (q-p)/(r-q) with reduced denominator 2. -/
def H1 : Prop := ∀ N : ℕ, ∃ q : ℕ, N < q ∧ ok 1 q

/-- Unboundedly many primes q ≥ 3 have (q-p)/(r-q) an integer. -/
def H2 : Prop := ∀ N : ℕ, ∃ q : ℕ, N < q ∧ ok 0 q

theorem main : H1 → H2 → (∀ n : ℕ, 1 ≤ n → 0 < a n) := by
  intro h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne : {q : ℕ | a k < q ∧ ok (k + 1) q}.Nonempty := by
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
    · obtain ⟨q, hq, hp, h3, hd⟩ := h2 (a k)
      refine ⟨q, hq, hp, h3, ?_⟩
      rw [hd, h]
    · obtain ⟨q, hq, hp, h3, hd⟩ := h1 (a k)
      refine ⟨q, hq, hp, h3, ?_⟩
      rw [hd, h]
  have hm := Nat.sInf_mem hne
  show 0 < sInf {q : ℕ | a k < q ∧ ok (k + 1) q}
  exact lt_of_le_of_lt (Nat.zero_le _) hm.1

end OMA.R_oeis_a179479_R1



/-!
# A179479: consecutive prime triplets with reduced gap denominator two

The lower prime triplet consists of p, p+2 and p+6. Beyond 3 it cannot
contain any further prime in its two gaps. Its reduced gap ratio is therefore
1/2. The infinitude of this prime triplet remains an open conjecture.
The complementary denominator-one step is a published consequence of
Banks, Freiberg and Turnage-Butterbaugh, Corollary 2 (2015),
https://arxiv.org/abs/1311.7003.

Source: https://oeis.org/A179479
Credit: @YouXiangyu
-/

namespace OMA.R_oeis_a179479_R1_H1_R1

open OMA.S_oeis_a179479

/-- The lower prime-triplet conjecture. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

/-- In a lower prime triplet beyond 3, the first and last elements are
exactly the neighbors of the middle prime, using the sequence's indexing. -/
def H2 : Prop :=
  ∀ p : ℕ, 3 < p → p.Prime → (p + 2).Prime → (p + 6).Prime →
    prevP (p + 2) = p ∧ nextP (p + 2) = p + 6

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1.H1 := by
  intro htrip hneighbor N
  obtain ⟨p, hpN, hp, hp2, hp6⟩ := htrip (N + 3)
  obtain ⟨hprev, hnext⟩ := hneighbor p (by omega) hp hp2 hp6
  refine ⟨p+2, by omega, hp2, by omega, ?_⟩
  rw [hprev, hnext]
  push_cast
  have ha : (p : ℚ) + 2 - p = 2 := by ring
  have hb : (p : ℚ) + 6 - (p + 2) = 4 := by ring
  rw [ha, hb]
  change ((2 : ℚ) / 4).den = 2
  rw [show (2 : ℚ) / 4 = ((1 : ℤ) : ℚ) / (2 : ℤ) by norm_num]
  exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 1) (by decide : (0 : ℤ) < 2) (by decide))

end OMA.R_oeis_a179479_R1_H1_R1



/-! The missing potential prime p+4 is a multiple of three. -/

open OMA.S_oeis_a179479

private theorem triplet_composites (p : ℕ) (hp3 : 3 < p) (hp : p.Prime)
    (hp2 : (p+2).Prime) :
    ¬(p+1).Prime ∧ ¬(p+3).Prime ∧ ¬(p+4).Prime ∧ ¬(p+5).Prime := by
  have oddp := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := oddp
  have ha : ¬ 3 ∣ p := fun hd =>
    (by omega : p ≠ 3) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd).symm
  have hb : ¬ 3 ∣ p+2 := fun hd =>
    (by omega : p+2 ≠ 3) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp2).mp hd).symm
  have hd4 : 3 ∣ p+4 := by
    have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with h | h | h
    · exact (ha (Nat.dvd_of_mod_eq_zero h)).elim
    · exact (hb (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod,h]))).elim
    · exact Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod,h])
  refine ⟨Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=3) hd4 (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a179479_R1_H1_R1.H2 := by
  intro p h3 hp hp2 hp6
  obtain ⟨h1,h3',h4,h5⟩ := triplet_composites p h3 hp hp2
  have hc (n : ℕ) : Nat.count Nat.Prime (n+1) =
      Nat.count Nat.Prime n + (if n.Prime then 1 else 0) := Nat.count_succ _ _
  have hc2 : Nat.count Nat.Prime (p+2) = Nat.count Nat.Prime p + 1 := by
    rw [show p+2=(p+1)+1 by omega,hc (p+1),hc p]
    simp [hp,h1]
  have hc6 : Nat.count Nat.Prime (p+6) = Nat.count Nat.Prime (p+2) + 1 := by
    rw [show p+6=(p+5)+1 by omega,hc (p+5),
      show p+5=(p+4)+1 by omega,hc (p+4),
      show p+4=(p+3)+1 by omega,hc (p+3),
      show p+3=(p+2)+1 by omega,hc (p+2)]
    simp [hp2,h3',h4,h5]
  constructor
  · simp [prevP,hc2,Nat.nth_count hp]
  · rw [nextP,←hc6,Nat.nth_count hp6]

namespace A179479Research

open OMA.S_oeis_a179479

/-- A gap between consecutive primes, with zero-based prime indices. -/
noncomputable def gap (i : ℕ) : ℕ := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i

/-- This is the reverse-divisibility direction of Corollary 2, with two gaps,
of Banks, Freiberg and Turnage-Butterbaugh, Acta Arithmetica 167 (2015). -/
def PublishedGapDivisibility : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ gap (i+1) ∣ gap i

/-- The arithmetic translation of the published theorem to the denominator-one branch. -/
theorem published_implies_even (h : PublishedGapDivisibility) :
    OMA.R_oeis_a179479_R1.H2 := by
  intro N
  obtain ⟨i,hiB,d,hd⟩ := h N
  let P := Nat.nth Nat.Prime
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have halt : P i < P (i+1) := hmono (by omega)
  have hblt : P (i+1) < P (i+2) := hmono (by omega)
  have hc : Nat.count Nat.Prime (P (i+1)) = i+1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hprev : prevP (P (i+1)) = P i := by simp only [prevP,hc,Nat.add_sub_cancel]; rfl
  have hnext : nextP (P (i+1)) = P (i+2) := by rw [nextP,hc]
  have hlarge := Nat.add_two_le_nth_prime (i+1)
  change i+1+2 ≤ P (i+1) at hlarge
  refine ⟨P (i+1),by omega,Nat.prime_nth_prime _,by omega,?_⟩
  rw [hprev,hnext,←Nat.cast_sub halt.le,←Nat.cast_sub hblt.le]
  change (((gap i : ℕ) : ℚ) / ((gap (i+1) : ℕ) : ℚ)).den = 1
  have hg : 0 < gap (i+1) := Nat.sub_pos_of_lt hblt
  have hgz : (gap (i+1) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hd,Nat.cast_mul,mul_div_cancel_left₀ _ hgz,Rat.den_natCast]

/-- The two branches are also necessary: when every search succeeds, the
strictly increasing sequence supplies arbitrarily large terms of each parity. -/
theorem all_terms_iff :
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ↔ OMA.R_oeis_a179479_R1.H1 ∧ OMA.R_oeis_a179479_R1.H2 := by
  constructor
  · intro hpos
    have mem (k : ℕ) : a k < a (k+1) ∧ ok (k+1) (a (k+1)) := by
      let S := {q : ℕ | a k < q ∧ ok (k+1) q}
      have he : S.Nonempty := by
        by_contra hn
        have hz : a (k+1) = 0 := by
          change sInf S = 0
          rw [Set.not_nonempty_iff_eq_empty.mp hn]
          exact Nat.sInf_empty
        exact (hpos (k+1) (by omega)).ne' hz
      exact Nat.sInf_mem he
    have grow : StrictMono a := strictMono_nat_of_lt_succ fun k => (mem k).1
    constructor
    · intro B
      refine ⟨a (2*B+1),(show B < 2*B+1 by omega).trans_le (grow.id_le _),?_⟩
      simpa [ok] using (mem (2*B)).2
    · intro B
      refine ⟨a (2*B+2),(show B < 2*B+2 by omega).trans_le (grow.id_le _),?_⟩
      simpa [ok,show (2*B+1+1)%2=0 by omega] using (mem (2*B+1)).2
  · rintro ⟨h1,h2⟩
    exact OMA.R_oeis_a179479_R1.main h1 h2

/-- Specialization of Dickson's conjecture to three distinct monic affine linear
forms. Only this explicitly displayed conjecture is used for the odd branch. -/
def DicksonTriples : Prop :=
  ∀ a b : ℕ, 0 < a → a < b →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, (¬ r ∣ t) ∧ (¬ r ∣ t+a) ∧ ¬ r ∣ t+b) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ t.Prime ∧ (t+a).Prime ∧ (t+b).Prime

private theorem triplets_are_admissible (r : ℕ) (hr : r.Prime) :
    ∃ t : ℕ, (¬r ∣ t) ∧ (¬r ∣ t+2) ∧ ¬r ∣ t+6 := by
  by_cases h : r ≤ 11
  · refine ⟨17,?_,?_,?_⟩
    all_goals
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hd
      omega
  · refine ⟨5,?_,?_,?_⟩
    all_goals
      intro hd
      have := Nat.le_of_dvd (by decide) hd
      omega

theorem odd_branch_of_dickson (h : DicksonTriples) : OMA.R_oeis_a179479_R1.H1 :=
  OMA.R_oeis_a179479_R1_H1_R1.main
    (h 2 6 (by decide) (by decide) triplets_are_admissible)
    OMA.solution

theorem all_terms_iff_odd_branch (h : PublishedGapDivisibility) :
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ↔ OMA.R_oeis_a179479_R1.H1 :=
  ⟨fun ha => (all_terms_iff.mp ha).1,fun ho => all_terms_iff.mpr ⟨ho,published_implies_even h⟩⟩

end A179479Research

#print axioms A179479Research.all_terms_iff_odd_branch
#print axioms A179479Research.odd_branch_of_dickson
