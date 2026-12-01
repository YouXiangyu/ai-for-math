import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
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
# Prime concatenation witnesses in A375552 and A375553

Assuming the two-form case of Dickson's conjecture, every prime q other
than 2 and 5 occurs as the least witness at arbitrarily large prime inputs.
The resulting first-occurrence list, with 2 and 5 prepended, is injective
and contains all primes. Because the official definition assigns zero to an
empty search, the full permutation claim under Dickson is equivalent to the
existence of a witness at each individual prime input.

Without Dickson, all candidates below any prescribed bound can still be
excluded at arbitrarily large prime inputs. The modular separation lemma
for two fixed candidate values is unconditional as well.

* OEIS A375552: https://oeis.org/A375552
* OEIS A375553: https://oeis.org/A375553
* Definitions: the Left to Solve statement by @max-otc.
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
namespace A375552Isolation

open OMA.S_oeis_a375552

private def radix (v : ℕ) : ℕ := 10 ^ (Nat.digits 10 v).length
private def constant (v : ℕ) : ℕ := (radix v + 1) * v

private theorem positive_radix (v : ℕ) : 0 < radix v := by
  dsimp [radix]; positivity

private theorem determinant_pos {v q : ℕ} (h : v < q) :
    radix q * constant v < radix v * constant q := by
  have hd : v < radix v := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hq := positive_radix q
  have hv := positive_radix v
  calc
    radix q * constant v = radix q * (radix v * v + v) := by unfold constant; ring
    _ < radix q * (radix v * (v + 1)) := by
      apply Nat.mul_lt_mul_of_pos_left _ hq
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ radix q * (radix v * q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ < radix v * constant q := by
      have hp : 0 < radix v * q := Nat.mul_pos hv (by omega)
      unfold constant
      nlinarith

/-- A single modular constraint can forbid candidate v without imposing a
prime divisor on the input or the prescribed target concatenation at q.
The auxiliary prime may exceed any chosen bound, so constraints for
different v can use pairwise distinct moduli. -/
theorem separate_candidates {v q : ℕ} (hv : 0 < v) (hvq : v < q) (X : ℕ) :
    ∃ r t : ℕ, r.Prime ∧ X < r ∧ r ∣ cat (t+v) v ∧ ¬r ∣ t ∧ ¬r ∣ cat (t+q) q := by
  let a := radix v
  let b := constant v
  let c := radix q
  let d := constant q
  have ha : 0 < a := positive_radix v
  have hb : 0 < b := by dsimp [b,constant]; positivity
  have delta : c*b < a*d := determinant_pos hvq
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (X+a*d+c*b+b+a+2)
  let : Fact r.Prime := ⟨hp⟩
  have az : (a : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have bz : (b : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hb ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  let t : ZMod r := -(b : ZMod r) / a
  have elim : (a : ZMod r)*t+b=0 := by dsimp [t]; field_simp; ring
  have ev (k : ℕ) : (cat (t.val+k) k : ZMod r) = (radix k : ZMod r)*t+constant k := by
    simp only [cat,radix,constant,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    ring
  refine ⟨r,t.val,hp,by omega,(ZMod.natCast_eq_zero_iff _ _).mp (by rw [ev]; exact elim),?_,?_⟩
  · intro h
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at ht
    have hb0 : (b : ZMod r) = 0 := by simpa [ht] using elim
    exact bz hb0
  · intro h
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ev] at hzero
    change (c : ZMod r)*t+d=0 at hzero
    have he : ((a*d : ℕ) : ZMod r) = ((c*b : ℕ) : ZMod r) := by
      push_cast
      linear_combination (a : ZMod r)*hzero - (c : ZMod r)*elim
    have heNat := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (show a*d < r by omega) (show c*b < r by omega)
    omega

end A375552Isolation

#print axioms A375552Isolation.separate_candidates

namespace A375552Coverage

open OMA.S_oeis_a375552 A375552Dickson

private theorem cat_congr {m x y : ℕ} (h : x ≡ y [MOD m]) (v : ℕ) :
    cat (x+v) v ≡ cat (y+v) v [MOD m] :=
  ((h.add_right v).mul_right _).add_right v

private def System (q k m b : ℕ) : Prop :=
  0 < m ∧ 10 ∣ m ∧
  (∀ s : ℕ, s.Prime → s ∣ m → ¬s ∣ b ∧ ¬s ∣ cat (b+q) q) ∧
  ∀ v < k, v.Prime → ∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ∣ cat (b+v) v

private theorem build_system {q : ℕ} (hq : q.Prime) (hne2 : q ≠ 2) (hne5 : q ≠ 5)
    (k : ℕ) (hk : k ≤ q) : ∃ m b, System q k m b := by
  induction k with
  | zero =>
    refine ⟨10,1,by decide,dvd_refl _,?_,by omega⟩
    intro s hs hten
    refine ⟨hs.not_dvd_one, ?_⟩
    intro hcat
    have hpow : s ∣ 10 ^ (Nat.digits 10 q).length := by
      have hlen : 0 < (Nat.digits 10 q).length := by
        by_contra! he
        have hz : Nat.digits 10 q = [] := List.length_eq_zero_iff.mp (by omega)
        exact hq.ne_zero (Nat.digits_eq_nil_iff_eq_zero.mp hz)
      exact hten.trans (dvd_pow_self _ (by omega))
    have hdq : s ∣ q := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right hpow (1+q))).mpr hcat
    have he := (Nat.prime_dvd_prime_iff_eq hs hq).mp hdq
    rcases hs.dvd_mul.mp (show s ∣ 2*5 from hten) with h|h
    · exact hne2 (he.symm.trans ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))
    · exact hne5 (he.symm.trans ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h))
  | succ k ih =>
    obtain ⟨m,b,hm,h10,good,old⟩ := ih (by omega)
    by_cases hkp : k.Prime
    · obtain ⟨r,t,hr,hrbig,block,rinput,rtarget⟩ :=
        A375552Isolation.separate_candidates hkp.pos (by omega : k < q) m
      have hc : m.Coprime r := (hr.coprime_iff_not_dvd.mpr
        (fun hd => (Nat.le_of_dvd hm hd).not_gt hrbig)).symm
      let u := Nat.chineseRemainder hc b t
      have hb : (u:ℕ) ≡ b [MOD m] := u.prop.1
      have ht : (u:ℕ) ≡ t [MOD r] := u.prop.2
      refine ⟨m*r,u,Nat.mul_pos hm hr.pos,h10.trans (dvd_mul_right ..),?_,?_⟩
      · intro s hs hd
        rcases hs.dvd_mul.mp hd with hsm | hsr
        · exact ⟨mt (hb.dvd_iff hsm).mp (good s hs hsm).1,
            mt ((cat_congr hb q).dvd_iff hsm).mp (good s hs hsm).2⟩
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
          exact ⟨mt (ht.dvd_iff (dvd_refl _)).mp rinput,
            mt ((cat_congr ht q).dvd_iff (dvd_refl _)).mp rtarget⟩
      · intro v hv hvp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · obtain ⟨s,hs,hsm,hd⟩ := old v hlt hvp
          exact ⟨s,hs,hsm.trans (dvd_mul_right ..),((cat_congr hb v).dvd_iff hsm).mpr hd⟩
        · exact ⟨r,hr,dvd_mul_left ..,((cat_congr ht _).dvd_iff (dvd_refl _)).mpr block⟩
    · refine ⟨m,b,hm,h10,good,?_⟩
      intro v hv hvp
      have hne : v ≠ k := fun e => hkp (e ▸ hvp)
      exact old v (by omega) hvp

/-- Under two-form Dickson, each prescribed prime except 2 and 5 is the least
concatenation witness for an arbitrarily large prime input. -/
theorem each_prime_is_least (h : DicksonPair) {q : ℕ} (hq : q.Prime)
    (hne2 : q ≠ 2) (hne5 : q ≠ 5) (X : ℕ) :
    ∃ n, X < Nat.nth Nat.Prime n ∧ b n = q := by
  obtain ⟨m,b0,hm,h10,good,old⟩ := build_system hq hne2 hne5 q le_rfl
  let b' := b0 + m*(X+m+1)
  have mge10 := Nat.le_of_dvd hm h10
  have bbig : X+m < b' := by
    have hle := Nat.le_mul_of_pos_left (X+m+1) hm
    dsimp [b']; omega
  have hbb : b' ≡ b0 [MOD m] := by simp [b',Nat.ModEq,Nat.add_mod]
  let A := 10 ^ (Nat.digits 10 q).length
  have hA : 0 < A := by dsimp [A]; positivity
  have hadm (s : ℕ) (hs : s.Prime) : ∃ t : ℕ,
      ¬s ∣ m*t+b' ∧ ¬s ∣ (m*A)*t+cat (b'+q) q := by
    by_cases hsM : s ∣ m
    · refine ⟨0,?_,?_⟩
      · simpa only [Nat.mul_zero,Nat.zero_add] using mt (hbb.dvd_iff hsM).mp (good s hs hsM).1
      · simpa only [Nat.mul_zero,Nat.zero_add] using
          mt ((cat_congr hbb q).dvd_iff hsM).mp (good s hs hsM).2
    · have hs10 : ¬s ∣ 10 := fun hd => hsM (hd.trans h10)
      have hs2 : s ≠ 2 := fun he => hs10 (he ▸ (by decide : 2 ∣ 10))
      have hsA : ¬s ∣ m*A := fun hd => (hs.dvd_mul.mp hd).elim hsM (fun hg => hs10 (hs.dvd_of_dvd_pow hg))
      exact A375552Dickson.pair_locally_avoidable hs (by have := hs.two_le; omega) hsM hsA
  obtain ⟨t,htp,htq⟩ := h m b' (m*A) (cat (b'+q) q) hm (Nat.mul_pos hm hA) hadm
  let p := m*t+b'
  let n := Nat.count Nat.Prime p
  have hp : p.Prime := htp
  have hpn : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hpt : p ≡ b0 [MOD m] := by
    have he : p ≡ b' [MOD m] := by simp [p,Nat.ModEq,Nat.add_mod]
    exact he.trans hbb
  have hcat : (cat (p+q) q).Prime := by
    have he : cat (p+q) q = m*A*t+cat (b'+q) q := by dsimp [cat,p,A]; ring
    rwa [he]
  have hmem : q ∈ {v : ℕ | v.Prime ∧ (cat (Nat.nth Nat.Prime n + v) v).Prime} :=
    ⟨hq,by simpa only [hpn] using hcat⟩
  refine ⟨n,by rw [hpn]; dsimp [p]; omega,le_antisymm (Nat.sInf_le hmem) ?_⟩
  apply le_csInf ⟨q,hmem⟩
  rintro v ⟨hvp,hvprime⟩
  by_contra! hv
  obtain ⟨s,hs,hsm,hd⟩ := old v hv hvp
  have hd' := ((cat_congr hpt v).dvd_iff hsm).mpr hd
  rw [hpn] at hvprime
  have hsp : s < p := by have := Nat.le_of_dvd hm hsm; dsimp [p]; omega
  have hw : 0 < 10^(Nat.digits 10 v).length := by positivity
  have hvlt : s < cat (p+v) v := by
    dsimp [cat]
    have := Nat.le_mul_of_pos_right (p+v) hw
    omega
  exact (Nat.not_prime_of_dvd_of_lt hd' hs.two_le hvlt) hvprime

private theorem b_mem_range (n : ℕ) : b n ∈ Set.range c := by
  classical
  obtain ⟨j,hj,he⟩ := OMA.R_oeis_a375552_R1_H1_R1.first_value n
  refine ⟨Nat.count (fun i => i ∈ firstIdx) j + 2, ?_⟩
  change b (Nat.nth (fun i => i ∈ firstIdx) (Nat.count (fun i => i ∈ firstIdx) j)) = b n
  rw [Nat.nth_count (p := fun i => i ∈ firstIdx) hj,he]

/-- Conditional coverage of every prime, including the two prepended entries. -/
theorem covers_primes (h : DicksonPair) {q : ℕ} (hq : q.Prime) : q ∈ Set.range c := by
  by_cases h2 : q = 2
  · exact ⟨0,h2.symm⟩
  by_cases h5 : q = 5
  · exact ⟨1,h5.symm⟩
  obtain ⟨n,_,hn⟩ := each_prime_is_least h hq h2 h5 0
  exact hn ▸ b_mem_range n

/-- Under two-form Dickson the original permutation conjecture is equivalent
to existence of an individual witness at every input. The zero default in
the registered Lean definition accounts for this remaining condition. -/
theorem permutation_iff_no_failed_search (h : DicksonPair) :
    (Function.Injective c ∧ Set.range c = {q : ℕ | q.Prime}) ↔
    ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime := by
  classical
  constructor
  · rintro ⟨_,hr⟩ n
    have hbn := b_mem_range n
    rw [hr] at hbn
    change (b n).Prime at hbn
    by_contra! hempty
    let S := {v : ℕ | v.Prime ∧ (cat (Nat.nth Nat.Prime n + v) v).Prime}
    have he : S = ∅ := Set.eq_empty_of_forall_notMem (fun v hv => hempty v hv.1 hv.2)
    have hbzero : b n = 0 := by change sInf S = 0; rw [he]; exact Nat.sInf_empty
    exact hbn.ne_zero hbzero
  · intro he
    refine ⟨A375552Dickson.injective_of_dickson h, Set.Subset.antisymm ?_ (fun _ hq => covers_primes h hq)⟩
    rintro _ ⟨k,rfl⟩
    rcases k with _ | (_ | k)
    · exact Nat.prime_two
    · exact (by decide : Nat.Prime 5)
    · let n := Nat.nth (fun j => j ∈ firstIdx) k
      change (b n).Prime
      exact (Nat.sInf_mem (show {v : ℕ | v.Prime ∧
        (cat (Nat.nth Nat.Prime n + v) v).Prime}.Nonempty from he n)).1

end A375552Coverage

#print axioms A375552Coverage.each_prime_is_least
#print axioms A375552Coverage.permutation_iff_no_failed_search
