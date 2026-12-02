import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! An exact sharp bound for OEIS A306540. Decimal zeros after the point are
allowed, as in the source entry. The interval is closed on the 99 side and
open at 101, since 101 begins with neither prescribed prefix. -/
namespace A306540

/-- A decimal significand beginning with 99 or 100, padded by terminal zeros. -/
def Prefix (x : ℕ) : Prop := ∃ m : ℕ, 99*10^m ≤ 100*x ∧ 100*x < 101*10^m

/-- The least positive exponent whose power begins with one of the two specified prefixes. -/
noncomputable def a (n : ℕ) := sInf {k : ℕ | 0<k ∧ Prefix (n^k)}

lemma prefix_iff_quotient (x : ℕ) : Prefix x ↔ ∃ m : ℕ, (100*x)/10^m=99 ∨ (100*x)/10^m=100 := by
  constructor
  · rintro ⟨m,lo,hi⟩
    refine ⟨m,?_⟩
    have hd : 0 < 10^m := by positivity
    have l := (Nat.le_div_iff_mul_le hd).mpr lo
    have h := (Nat.div_lt_iff_lt_mul hd).mpr hi
    omega
  · rintro ⟨m,h⟩
    have hd : 0 < 10^m := by positivity
    refine ⟨m,(Nat.le_div_iff_mul_le hd).mp (by omega),(Nat.div_lt_iff_lt_mul hd).mp (by omega)⟩

private lemma log_window :
    Real.log 10 / 232 < Real.log ((100:ℝ)/99) ∧
    Real.log 10 / 232 < Real.log ((101:ℝ)/100) := by
  constructor
  · have h : (10:ℝ)<(100/99:ℝ)^232 := by norm_num
    have l := Real.log_lt_log (by norm_num : (0:ℝ)<10) h
    rw [Real.log_pow] at l
    norm_num at l ⊢; linarith
  · have h : (10:ℝ)<(101/100:ℝ)^232 := by norm_num
    have l := Real.log_lt_log (by norm_num : (0:ℝ)<10) h
    rw [Real.log_pow] at l
    norm_num at l ⊢; linarith

/-- Dirichlet with denominator at most 231 leaves an error of at most 1/232. -/
theorem exists_bounded (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 231 ∧ Prefix (n^k) := by
  let L := Real.log 10
  have hL : 0<L := Real.log_pos (by norm_num)
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  obtain ⟨k,hk,hmax,he⟩ := Real.exists_nat_abs_mul_sub_round_le (Real.log (n:ℝ)/L) (by decide : 0<231)
  let j : ℤ := round ((k:ℝ)*(Real.log (n:ℝ)/L))
  have hab : |(k:ℝ)*(Real.log (n:ℝ)/L)-(j:ℝ)| ≤ 1/232 := by norm_num [j] at he ⊢; exact he
  have hnonneg : 0 ≤ (k:ℝ)*(Real.log (n:ℝ)/L) := by positivity
  have hj : 0 ≤ j := by
    by_contra! bad
    have bad' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [(abs_le.mp hab).2]
  let m:=j.toNat
  have hm : (j:ℝ)=(m:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj).symm
  rw [hm] at hab
  have le1:=mul_le_mul_of_nonneg_right (abs_le.mp hab).1 hL.le
  have le2:=mul_le_mul_of_nonneg_right (abs_le.mp hab).2 hL.le
  have z : ((k:ℝ)*(Real.log (n:ℝ)/L)-(m:ℝ))*L = k*Real.log (n:ℝ)-m*L := by field_simp
  rw [z] at le1 le2
  have low := log_window.1
  have high := log_window.2
  rw [Real.log_div (by norm_num) (by norm_num)] at low high
  have l1 : Real.log ((99:ℝ)*10^m) < Real.log (100*(n:ℝ)^k) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    change Real.log 99 + m*L < Real.log 100 + k*Real.log (n:ℝ)
    change L/232 < _ at low
    linarith
  have l2 : Real.log (100*(n:ℝ)^k) < Real.log (101*10^m) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    change Real.log 100 + k*Real.log (n:ℝ) < Real.log 101 + m*L
    change L/232 < _ at high
    linarith
  have b1 := (Real.log_lt_log_iff (by positivity) (by positivity)).mp l1
  have b2 := (Real.log_lt_log_iff (by positivity) (by positivity)).mp l2
  refine ⟨k,hk,hmax,m,?_,?_⟩
  · exact_mod_cast b1.le
  · exact_mod_cast b2

lemma bounded (n : ℕ) (hn : 1 ≤ n) : a n ≤ 231 := by
  obtain ⟨k,hk,hb,hw⟩:=exists_bounded n hn
  exact (Nat.sInf_le (s := {j : ℕ | 0<j ∧ Prefix (n^j)}) ⟨hk,hw⟩).trans hb

private lemma before_endpoint (k : ℕ) (hk : 1≤k) (hb : k≤230) : ¬ Prefix (101^k) := by
  have hp : 0 < (10:ℝ)^(2*k) := by positivity
  have iden : ((101:ℝ)/100)^k = (101:ℝ)^k / (10:ℝ)^(2*k) := by rw [div_pow,pow_mul]; norm_num
  have l : (101:ℝ)/100 ≤ ((101:ℝ)/100)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤101/100) hk
  have u : ((101:ℝ)/100)^k < 99/10 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤101/100) hb).trans_lt (by norm_num)
  rw [iden,le_div_iff₀ hp] at l
  rw [iden,div_lt_iff₀ hp] at u
  have lo : (101:ℕ)*10^(2*k) ≤ 100*101^k := by exact_mod_cast (show (101:ℝ)*10^(2*k) ≤ 100*101^k by linarith)
  have hi : (100:ℕ)*101^k < 99*10^(2*k+1) := by
    exact_mod_cast (show (100:ℝ)*101^k < 99*10^(2*k+1) by rw [pow_succ]; linarith)
  rintro ⟨m,h₁,h₂⟩
  by_cases hm : m ≤ 2*k
  · have h := Nat.mul_le_mul_left 101 (Nat.pow_le_pow_right (by decide : 0<10) hm)
    omega
  · have h := Nat.mul_le_mul_left 99 (Nat.pow_le_pow_right (by decide : 0<10) (show 2*k+1≤m by omega))
    omega

/-- The upper bound is optimal already at the base 101. -/
theorem sharp : a 101 = 231 := by
  have he:=exists_bounded 101 (by decide)
  obtain ⟨k,hk,_,hw⟩:=he
  have hmem:=Nat.sInf_mem (s := {j : ℕ | 0<j ∧ Prefix (101^j)}) ⟨k,hk,hw⟩
  change 0 < a 101 ∧ Prefix (101^(a 101)) at hmem
  apply Nat.le_antisymm (bounded 101 (by decide))
  by_contra! bad
  exact before_endpoint _ hmem.1 (by omega) hmem.2

end A306540
