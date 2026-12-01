import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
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

A final theorem derives injectivity from the two-form Dickson conjecture alone, even if individual searches can fail. This file also proves the unconditional exclusion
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

namespace A375552Dickson

open OMA.S_oeis_a375552

/-- The two-form case of Dickson's prime-tuples conjecture, with positive slopes. -/
def DicksonPair : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < c →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, (¬r ∣ a*t+b) ∧ ¬r ∣ c*t+d) →
    ∃ t : ℕ, (a*t+b).Prime ∧ (c*t+d).Prime

private theorem pair_locally_avoidable {a b c d r : ℕ} (hr : r.Prime) (hthree : 2 < r)
    (ha : ¬r ∣ a) (hc : ¬r ∣ c) :
    ∃ t : ℕ, (¬r ∣ a*t+b) ∧ ¬r ∣ c*t+d := by
  let : Fact r.Prime := ⟨hr⟩
  let bad : Finset (ZMod r) := {-(b : ZMod r) / a, -(d : ZMod r) / c}
  have hcard : bad.card < Fintype.card (ZMod r) := by
    rw [ZMod.card]
    have h := Finset.card_insert_le (-(b : ZMod r) / a) {-(d : ZMod r) / c}
    simp only [Finset.card_singleton] at h
    exact h.trans_lt hthree
  obtain ⟨u,hu⟩ : ∃ u : ZMod r, u ∉ bad := by
    by_contra! e
    have h := Finset.eq_univ_of_forall e
    rw [h,Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  have avoid (A B : ℕ) (hA : ¬r ∣ A) (hroot : -(B : ZMod r) / A ∈ bad) :
      ¬r ∣ A*u.val+B := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hz
    have hAz : (A : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hA
    have he : u = -(B : ZMod r) / A := (eq_div_iff hAz).2
      ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left hz))
    exact hu (he ▸ hroot)
  exact ⟨u.val,avoid a b ha (by simp [bad]),avoid c d hc (by simp [bad])⟩

private theorem blocker_pos (q : ℕ) (hq : 2 ≤ q) : 2 ≤ cat (q-1) q := by
  unfold cat
  omega

/-- Dickson applied to only two linear forms produces arbitrarily large *positive*
least concatenation witnesses. No hypothesis about failed searches at other inputs is used. -/
theorem unbounded_of_dickson (h : DicksonPair) (B : ℕ) : ∃ n, B < b n := by
  let K := max B 5
  let d (q : ℕ) := cat (q-1) q
  let M := ∏ q ∈ Finset.Icc 2 K, d q
  have hm : 0 < M := by
    apply Finset.prod_pos
    intro q hq
    exact (by decide : 0 < 2).trans_le (blocker_pos q (Finset.mem_Icc.mp hq).1)
  have hf (q : ℕ) (h2 : 2 ≤ q) (hK : q ≤ K) : d q ∣ M :=
    Finset.dvd_prod_of_mem d (Finset.mem_Icc.mpr ⟨h2,hK⟩)
  have hK5 : 5 ≤ K := le_max_right _ _
  have hD2 : d 2 = 12 := by rfl
  have hD5 : d 5 = 45 := by rfl
  have h12 : 12 ∣ M := hD2 ▸ hf 2 (by decide) (by omega)
  have h45 : 45 ∣ M := hD5 ▸ hf 5 (by decide) hK5
  have hM2 : 2 ∣ M := dvd_trans (by decide : 2 ∣ 12) h12
  have hM5 : 5 ∣ M := dvd_trans (by decide : 5 ∣ 45) h45
  have hMbig := Nat.le_of_dvd hm h12
  obtain ⟨q,hq,hqK,hqm⟩ := Nat.exists_prime_gt_modEq_one K hm.ne'
  let A := 10 ^ (Nat.digits 10 q).length
  have hA : 0 < A := by dsimp [A]; positivity
  let C := M * A
  let D := (M-1+q)*A+q
  have localCond (r : ℕ) (hr : r.Prime) : ∃ t : ℕ,
      (¬r ∣ M*t+(M-1)) ∧ ¬r ∣ C*t+D := by
    by_cases hrM : r ∣ M
    · let : Fact r.Prime := ⟨hr⟩
      have hm0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrM
      have hq1 : (q : ZMod r) = 1 := by
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff q 1 r).mpr (hqm.of_dvd hrM)
      have hpred : ((M - 1 : ℕ) : ZMod r) = -1 := by
        rw [Nat.cast_sub (by omega),Nat.cast_one,hm0,zero_sub]
      refine ⟨0, ?_, ?_⟩
      · simp only [Nat.mul_zero, Nat.zero_add]
        rw [← ZMod.natCast_eq_zero_iff, hpred]
        exact neg_ne_zero.mpr one_ne_zero
      · simp only [Nat.mul_zero, Nat.zero_add]
        rw [← ZMod.natCast_eq_zero_iff]
        simp [D, Nat.cast_add, Nat.cast_mul, hpred, hq1]
    · have hr2 : r ≠ 2 := fun e => hrM (e ▸ hM2)
      have hr5 : r ≠ 5 := fun e => hrM (e ▸ hM5)
      have hnot10 : ¬r ∣ 10 := by
        intro hd
        rcases hr.dvd_mul.mp (show r ∣ 2*5 from hd) with h2|h5
        · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
        · exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h5)
      have hrC : ¬ r ∣ C := by
        intro hd
        rcases hr.dvd_mul.mp hd with hM|ha
        · exact hrM hM
        · exact hnot10 (hr.dvd_of_dvd_pow ha)
      exact pair_locally_avoidable hr (by have := hr.two_le; omega) hrM hrC
  obtain ⟨t,htp,htq⟩ := h M (M-1) C D hm (Nat.mul_pos hm hA) localCond
  let p := M*t+(M-1)
  let n := Nat.count Nat.Prime p
  have hn : Nat.nth Nat.Prime n = p := Nat.nth_count htp
  have hqgood : (cat (p+q) q).Prime := by
    have he : cat (p+q) q = C*t+D := by dsimp [cat,C,D,p,A]; ring
    rwa [he]
  have hb : (b n).Prime ∧ (cat (p+b n) (b n)).Prime := by
    have hmemb := Nat.sInf_mem (show {v : ℕ | v.Prime ∧
      (cat (Nat.nth Nat.Prime n + v) v).Prime}.Nonempty from
      ⟨q,hq,by simpa only [hn] using hqgood⟩)
    change (b n).Prime ∧ (cat (Nat.nth Nat.Prime n + b n) (b n)).Prime at hmemb
    simpa only [hn] using hmemb
  refine ⟨n,lt_of_not_ge ?_⟩
  intro small
  let v := b n
  have hv : 2 ≤ v := hb.1.two_le
  have vdM := hf v hv (small.trans (le_max_left _ _))
  let A' := 10 ^ (Nat.digits 10 v).length
  have he : cat (p+v) v = M*((t+1)*A') + d v := by
    have hvv : p+v = M*(t+1)+(v-1) := by dsimp [p]; rw [Nat.mul_add,Nat.mul_one]; omega
    dsimp [cat,d,A']
    rw [hvv]
    ring
  have proper : d v < cat (p+v) v := by
    rw [he]; have hp' : 0 < M*((t+1)*A') := by dsimp [A']; positivity
    omega
  apply (Nat.not_prime_of_dvd_of_lt (m := d v) ?_ (blocker_pos v hv) proper) hb.2
  rw [he]
  exact dvd_add (dvd_trans vdM (dvd_mul_right ..)) (dvd_refl _)

/-- Unbounded first-occurrence values suffice even if some candidate sets are empty.
Their default least value, zero, cannot collide with the two prepended primes. -/
private theorem injective_of_unbounded (hu : ∀ B, ∃ n, B < b n) :
    Function.Injective c := by
  classical
  have hinf : firstIdx.Infinite := by
    intro hfin
    obtain ⟨B,hB⟩ := (hfin.image b).bddAbove
    obtain ⟨n,hn⟩ := hu B
    obtain ⟨i,hi,hei⟩ := OMA.R_oeis_a375552_R1_H1_R1.first_value n
    exact (hB ⟨i,hi,hei⟩).not_gt hn
  have hfirst : (Set.ofPred (fun i => i ∈ firstIdx)).Infinite := hinf
  have no25 (n : ℕ) : b n ≠ 2 ∧ b n ≠ 5 := by
    let S := {v : ℕ | v.Prime ∧ (cat (Nat.nth Nat.Prime n + v) v).Prime}
    by_cases he : S.Nonempty
    · have hmem := Nat.sInf_mem he
      change (b n).Prime ∧ (cat (Nat.nth Nat.Prime n + b n) (b n)).Prime at hmem
      exact OMA.R_oeis_a375552_R1_H1_R1.avoid_end_digits (Nat.prime_nth_prime _).pos hmem.2
    · have hz : b n = 0 := by
        change sInf S = 0
        rw [Set.not_nonempty_iff_eq_empty.mp he]
        exact Nat.sInf_empty
      omega
  have inj : Function.Injective (fun i => b (Nat.nth (fun j => j ∈ firstIdx) i)) := by
    intro i j he
    apply (Nat.nth_strictMono hfirst).injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.nth_mem_of_infinite hfirst j) _ hlt he
    · exact (Nat.nth_mem_of_infinite hfirst i) _ hgt he.symm
  intro i j he
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  · rfl
  · norm_num [c] at he
  · exact ((no25 _).1 he.symm).elim
  · norm_num [c] at he
  · rfl
  · exact ((no25 _).2 he.symm).elim
  · exact ((no25 _).1 he).elim
  · exact ((no25 _).2 he).elim
  · exact congrArg (fun x : ℕ => x + 2) (inj he)

/-- The two-linear-form case of Dickson's conjecture implies the injectivity
assertion of the original OEIS permutation conjecture. -/
theorem injective_of_dickson (h : DicksonPair) : Function.Injective c :=
  injective_of_unbounded (unbounded_of_dickson h)

end A375552Dickson

#print axioms A375552Dickson.unbounded_of_dickson
#print axioms A375552Dickson.injective_of_dickson