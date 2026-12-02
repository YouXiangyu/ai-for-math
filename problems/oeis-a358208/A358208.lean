import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic

/-!
# A358208: sharing a factor with the running sum of aliquot sums

Source: https://oeis.org/A358208
Credit: @jarrettbranch

A358208 is `a(1) = 1, a(2) = 2, a(3) = 3`; for `n > 3`, `a(n)` is the smallest positive number not
occurring earlier that shares a factor with `Sum_{k=1..n-1} A001065(k)`, where `A001065(k)` is the
sum of the proper divisors of `k`: `1, 2, 3, 4, 5, 6, 8, 13, 10, ...`. The entry records:
*Conjecture: the sequence is a permutation of the positive integers.*

Conventions:
* `A001065(k)` is `∑ d ∈ Nat.properDivisors k, d`. The sum is over the indices `k = 1..n-1` (not
  over the terms), as in the entry's example: `a(7) = 8` because
  `∑_{k=1}^{6} A001065(k) = 12`.
* "Shares a factor" is `gcd > 1`. `terms n` is `[a(1), ..., a(n+3)]`, so the next term has index
  `N = n + 4` and uses the sum over `k = 1..n+3`. A multiple of that sum always qualifies (the sum
  is at least 2 from `N = 4` on), so `sInf` is the actual minimum.
* The sequence is injective by construction, so being a permutation means every positive integer
  occurs. `main` states this.
-/

namespace OMA.S_oeis_a358208

/-- `∑_{k=1}^{m} A001065(k)`, the sum of the aliquot sums of `1, ..., m`. -/
def aliquotTotal (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ Nat.properDivisors k, d

/-- `terms n = [a(1), ..., a(n+3)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ 1 < Nat.gcd m (aliquotTotal (n + 3))}]

end OMA.S_oeis_a358208

namespace OMA.R_oeis_a358208_R1
open OMA.S_oeis_a358208

lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hl := ih h; simp only [List.sum_cons]; omega

lemma prefix_mono {u v x : ℕ} (huv : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => exact hx
  | succ d ih => exact List.mem_append_left _ (ih (by omega))

/-- At some finite stage, every value below m that ever occurs has appeared. -/
lemma finite_prefix (m : ℕ) : ∃ t, ∀ y < m, (∃ j, y ∈ terms j) → y ∈ terms t := by
  induction m with
  | zero => exact ⟨0,by omega⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases h : ∃ j, m ∈ terms j
    · obtain ⟨j,hj⟩ := h
      refine ⟨max t j,fun y hy hev => ?_⟩
      rcases Nat.lt_or_ge y m with hl | hh
      · exact prefix_mono (le_max_left _ _) (ht y hl hev)
      · have he : y=m := by omega
        exact he ▸ prefix_mono (le_max_right _ _) hj
    · refine ⟨t,fun y hy hev => ?_⟩
      by_cases hl : y < m
      · exact ht y hl hev
      · have he : y=m := by omega
        exact (h (he ▸ hev)).elim

/-- A positive multiple of p appears if p divides arbitrarily late aliquot totals. -/
theorem covers_multiples {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hrec : ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ p ∣ aliquotTotal N) : ∃ j, m ∈ terms j := by
  by_contra hmiss
  obtain ⟨T,hT⟩ := finite_prefix (m+1)
  obtain ⟨N,hN,hpN⟩ := hrec (T+3)
  let j := N-3
  have he : j+3=N := by dsimp [j];omega
  have hTj : T ≤ j := by omega
  let A : Set ℕ := {y | 1 ≤ y ∧ y ∉ terms j ∧ 1 < Nat.gcd y (aliquotTotal (j+3))}
  have hdm : p ∣ Nat.gcd m (aliquotTotal (j+3)) := Nat.dvd_gcd hpm (by rwa [he])
  have hmem : m ∈ A := ⟨hm,fun h => hmiss ⟨j,h⟩,
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hdm)⟩
  have hs : sInf A ∈ A := Nat.sInf_mem ⟨m,hmem⟩
  have hle : sInf A ≤ m := Nat.sInf_le hmem
  have happ : sInf A ∈ terms (j+1) := by
    rw [terms]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact hs.2.1 (prefix_mono hTj (hT _ (by omega) ⟨j+1,happ⟩))

/-- Conversely, occurrence of all positive integers forces every prime to divide
arbitrarily late totals, by looking for a sufficiently large power of the prime. -/
theorem recurrence_necessary
    (hall : ∀ m : ℕ, 1 ≤ m → ∃ j, m ∈ terms j) (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n := by
  let E := (terms B).sum+1
  let v := p^E
  have hvpos : 0 < v := pow_pos hp.pos _
  have hbig : (terms B).sum < v := by
    have hx : E < p^E := Nat.lt_pow_self hp.one_lt
    dsimp [v,E] at *;omega
  have hnold : v ∉ terms B := fun h => (not_le.mpr hbig) (member_le_sum _ h)
  have hev := hall v hvpos
  let t := Nat.find hev
  have hAt : v ∈ terms t := Nat.find_spec hev
  have hBt : B < t := by
    by_contra! hb
    exact hnold (prefix_mono hb hAt)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hnot : v ∉ terms j := Nat.find_min hev (show j < t by omega)
  rw [hj,terms,List.mem_append] at hAt
  rcases hAt with ha | ha
  · exact (hnot ha).elim
  let A : Set ℕ := {y | 1 ≤ y ∧ y ∉ terms j ∧ 1 < Nat.gcd y (aliquotTotal (j+3))}
  have heq : v = sInf A := List.mem_singleton.mp ha
  have hne : A.Nonempty := by
    by_contra hh
    have hz : A=∅ := Set.not_nonempty_iff_eq_empty.mp hh
    simp [hz] at heq
    omega
  have hvA : v ∈ A := heq ▸ Nat.sInf_mem hne
  refine ⟨j+3,by omega,?_⟩
  by_contra hbad
  have cop : p.Coprime (aliquotTotal (j+3)) := hp.coprime_iff_not_dvd.mpr hbad
  have hc : v.Coprime (aliquotTotal (j+3)) := cop.pow_left E
  exact (ne_of_gt hvA.2.2) hc

/-- Static congruences for the small prime moduli. -/
def H1 : Prop := ∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n

/-- Static congruences for all remaining prime moduli. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n

theorem main : H1 → H2 → (∀ m : ℕ, 1 ≤ m → ∃ j, m ∈ terms j) := by
  intro hsmall hbig m hm
  by_cases ho : m=1
  · exact ⟨0,by simp [terms,ho]⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime ho
  refine covers_multiples hp hm (Nat.minFac_dvd _) ?_
  by_cases h : 7 ≤ p
  · exact hbig p hp h
  · have hh : p ∈ ({2,3,5} : Finset ℕ) := by
      have hh : p ≤ 6 := by omega
      interval_cases p <;> norm_num at *
    exact hsmall p hh

end OMA.R_oeis_a358208_R1

namespace OMA.A358208Small
open OMA.S_oeis_a358208 ArithmeticFunction

lemma total_step (n : ℕ) : aliquotTotal (n+1) + (n+1) = aliquotTotal n + sigma 1 (n+1) := by
  have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext k; simp; omega
  rw [aliquotTotal,hset,Finset.sum_insert (by simp),sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,aliquotTotal]
  omega

lemma recurrence_two (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 2 ∣ aliquotTotal n := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (B+2)
  have hstep := total_step (q-1)
  have he : q-1+1=q := by omega
  rw [he,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,hp.properDivisors] at hstep
  simp only [Finset.sum_singleton] at hstep
  by_cases h : 2 ∣ aliquotTotal q
  · exact ⟨q,by omega,h⟩
  · exact ⟨q-1,by omega,by omega⟩

lemma sigma_geometric_mod {q p : ℕ} (hq : q.Prime) (h : q ≡ 1 [MOD p]) (e : ℕ) :
    sigma 1 (q^e) ≡ e+1 [MOD p] := by
  rw [sigma_one_apply_prime_pow hq]
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    simpa only [one_pow] using ih.add (h.pow (e+1))

lemma sigma_dvd_of_exact_power {p r e y : ℕ} (hr : r.Prime) (hd : r^e ∣ y)
    (hn : ¬ r^(e+1) ∣ y) (hs : p ∣ sigma 1 (r^e)) : p ∣ sigma 1 y := by
  obtain ⟨c,rfl⟩ := hd
  have hnd : ¬r ∣ c := by
    intro h
    obtain ⟨v,rfl⟩ := h
    exact hn ⟨v,by rw [pow_succ,Nat.mul_assoc]⟩
  have hc : (r^e).Coprime c := (hr.coprime_iff_not_dvd.mpr hnd).pow_left e
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact dvd_mul_of_dvd_left hs _

lemma power_lift {q m L : ℕ} (hc : q.Coprime m) (hd : m.totient ∣ L) (u : ℕ) :
    q^(1+L*u) ≡ q [MOD m] := by
  obtain ⟨v,rfl⟩ := hd
  have h := (Nat.ModEq.pow_totient hc).pow (v*u)
  rw [←pow_mul,one_pow] at h
  simpa [pow_add,Nat.mul_assoc] using (Nat.ModEq.refl q).mul h

lemma recurrence_three (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 3 ∣ aliquotTotal n := by
  let e := 3*(B+1)+1
  let x := 13^e
  have hxB : B+1 ≤ x := by
    have h : e < 13^e := Nat.lt_pow_self (by decide)
    dsimp [x,e] at *;omega
  have hx3 : x % 3 = 1 := by
    have h := (show 13 ≡ 1 [MOD 3] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have hx4 : x % 4 = 1 := by
    have h := (show 13 ≡ 1 [MOD 4] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have hsx : sigma 1 x % 3 = 2 := by
    have h := sigma_geometric_mod (by decide : Nat.Prime 13) (by decide : 13 ≡ 1 [MOD 3]) e
    change sigma 1 x % 3 = (e+1)%3 at h
    dsimp [e] at h;omega
  have hsy : 3 ∣ sigma 1 (x+1) := by
    apply sigma_dvd_of_exact_power (r:=2) (e:=1) (by decide)
    · norm_num;omega
    · norm_num;omega
    · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]; decide
  have h0 := total_step (x-1)
  rw [show x-1+1=x from by omega] at h0
  have h1 := total_step x
  by_cases h : 3 ∣ aliquotTotal (x-1)
  · exact ⟨x-1,by omega,h⟩
  by_cases h' : 3 ∣ aliquotTotal x
  · exact ⟨x,by omega,h'⟩
  exact ⟨x+1,by omega,by omega⟩

/-- If the ordinary divisor sums vanish modulo five at the four neighboring
indices, the exceptional power contributes the missing residue class. -/
lemma five_block (t : ℕ) (ht : t % 5 = 2)
    (h1 : 5 ∣ sigma 1 (t+1)) (h2 : 5 ∣ sigma 1 (t+2)) (h3 : 5 ∣ sigma 1 (t+3))
    (h4 : sigma 1 (t+4) % 5 = 4) (h5 : 5 ∣ sigma 1 (t+5)) :
    ∃ n : ℕ, t ≤ n ∧ 5 ∣ aliquotTotal n := by
  have r1 := total_step t
  have r2 := total_step (t+1)
  have r3 := total_step (t+2)
  have r4 := total_step (t+3)
  have r5 := total_step (t+4)
  norm_num [Nat.add_assoc] at r2 r3 r4 r5
  by_cases c0 : 5 ∣ aliquotTotal t
  · exact ⟨t,le_rfl,c0⟩
  by_cases c1 : 5 ∣ aliquotTotal (t+1)
  · exact ⟨t+1,by omega,c1⟩
  by_cases c2 : 5 ∣ aliquotTotal (t+2)
  · exact ⟨t+2,by omega,c2⟩
  by_cases c4 : 5 ∣ aliquotTotal (t+4)
  · exact ⟨t+4,by omega,c4⟩
  exact ⟨t+5,by omega,by omega⟩


lemma force_sigma {y v p r e : ℕ} (hr : r.Prime) (h : y ≡ v [MOD r^(e+1)])
    (hv : r^e ∣ v) (hnv : ¬ r^(e+1) ∣ v) (hs : p ∣ sigma 1 (r^e)) : p ∣ sigma 1 y := by
  apply sigma_dvd_of_exact_power hr ?_ ?_ hs
  · exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_dvd (pow_dvd_pow r (by omega : e ≤ e+1)) h).trans (Nat.modEq_zero_iff_dvd.mpr hv))
  · intro hy
    exact hnv (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hy)))

lemma neighbor739 {t : ℕ} (h : t+4 ≡ 1481 [MOD 739^2]) : 5 ∣ sigma 1 (t+1) := by
  refine force_sigma (r:=739) (e:=1) (v:=1478) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+1=(t+4)-3 by omega]
    exact Nat.ModEq.sub_right (by omega : 3 ≤ t+4) (by decide : 3 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 739)];decide

lemma neighbor29 {t : ℕ} (h : t+4 ≡ 1481 [MOD 29^2]) : 5 ∣ sigma 1 (t+2) := by
  refine force_sigma (r:=29) (e:=1) (v:=1479) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+2=(t+4)-2 by omega]
    exact Nat.ModEq.sub_right (by omega : 2 ≤ t+4) (by decide : 2 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)];decide

lemma neighbor2 {t : ℕ} (h : t+4 ≡ 1481 [MOD 2^4]) : 5 ∣ sigma 1 (t+3) := by
  refine force_sigma (r:=2) (e:=3) (v:=1480) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+3=(t+4)-1 by omega]
    exact Nat.ModEq.sub_right (by omega : 1 ≤ t+4) (by decide : 1 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)];decide

lemma neighbor19 {t : ℕ} (h : t+4 ≡ 1481 [MOD 19^2]) : 5 ∣ sigma 1 (t+5) := by
  refine force_sigma (r:=19) (e:=1) (v:=1482) (by norm_num) ?_ (by decide) (by decide) ?_
  · exact h.add (Nat.ModEq.refl 1)
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)];decide

/-- 1481 is prime. The neighbors of a suitable power share the exact local
prime-power valuations of 1478, 1479, 1480 and 1482 at 739, 29, 2 and 19.
The period is a common multiple of their four totients and is 1 mod 5. -/
lemma recurrence_five (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 5 ∣ aliquotTotal n := by
  let L : ℕ := 8414153496
  let u : ℕ := 2+5*B
  let e : ℕ := 1+L*u
  let x : ℕ := 1481^e
  have hxB : B+4 ≤ x := by
    have hx : e < 1481^e := Nat.lt_pow_self (by decide)
    change e < x at hx
    have hBe : B+4 ≤ e := by dsimp [e,L,u];omega
    omega
  let t := x-4
  have htx : t+4=x := by dsimp [t];omega
  have hx5 : x % 5 = 1 := by
    have h := (show 1481 ≡ 1 [MOD 5] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have he5 : (e+1)%5=4 := by dsimp [e,L,u];omega
  have hcenter : sigma 1 (t+4) % 5 = 4 := by
    rw [htx]
    have h := sigma_geometric_mod (by norm_num : Nat.Prime 1481) (by decide : 1481 ≡ 1 [MOD 5]) e
    exact (show sigma 1 x % 5 = (e+1)%5 from h).trans he5
  have lift (m : ℕ) (hc : Nat.Coprime 1481 m) (hd : m.totient ∣ L) : t+4 ≡ 1481 [MOD m] := by
    rw [htx]
    exact power_lift (q:=1481) (m:=m) (L:=L) hc hd u
  have hm739 := lift (739^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm29 := lift (29^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm2 := lift (2^4) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm19 := lift (19^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  obtain ⟨n,hn,hdiv⟩ := five_block t (by omega) (neighbor739 hm739) (neighbor29 hm29)
    (neighbor2 hm2) hcenter (neighbor19 hm19)
  exact ⟨n,by omega,hdiv⟩

theorem small_prime_recurrence : OMA.R_oeis_a358208_R1.H1 := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact recurrence_two
  · exact recurrence_three
  · exact recurrence_five

/-- Positive integers with any of the three small prime divisors all occur. -/
theorem attained_of_small_factor {m : ℕ} (hm : 0 < m) (h : 2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m) :
    ∃ j : ℕ, m ∈ terms j := by
  rcases h with h | h | h
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 2) hm h recurrence_two
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 3) hm h recurrence_three
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 5) hm h recurrence_five

end OMA.A358208Small
#print axioms OMA.R_oeis_a358208_R1.recurrence_necessary
#print axioms OMA.R_oeis_a358208_R1.main
#print axioms OMA.A358208Small.small_prime_recurrence
#print axioms OMA.A358208Small.attained_of_small_factor
