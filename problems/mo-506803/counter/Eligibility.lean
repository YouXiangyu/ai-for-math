import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt

namespace NakaoEligibility

def InH3 (n : ℕ) : Prop :=
  Squarefree n ∧ Nat.Coprime n 290 ∧ 1000 < n ∧
    ¬ ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2

def nonNorm (n : ℕ) : Bool :=
  (List.range (n.sqrt + 1)).all fun p =>
    decide (3*p^2 + (n - 3*p^2).sqrt^2 ≠ n)

theorem nonNorm_iff (n : ℕ) :
    nonNorm n = true ↔ ¬ ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  unfold nonNorm
  rw [List.all_eq_true]
  constructor
  · rintro test ⟨p, q, h⟩
    have e : n = 3 * p.natAbs ^ 2 + q.natAbs ^ 2 := by
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natAbs_pow_two]
      exact h
    have hp : p.natAbs ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have ht := of_decide_eq_true (test p.natAbs (List.mem_range.mpr (by omega)))
    have hq : n - 3*p.natAbs^2 = q.natAbs^2 := by omega
    apply ht
    rw [hq, Nat.sqrt_eq']
    exact e.symm
  · intro hn p _
    apply decide_eq_true
    intro h
    apply hn
    refine ⟨p, (n-3*p^2).sqrt, ?_⟩
    exact_mod_cast h.symm

def test (n : ℕ) : Bool :=
  decide (Squarefree n ∧ Nat.Coprime n 290 ∧ 1000 < n) && nonNorm n

theorem test_iff (n : ℕ) : test n = true ↔ InH3 n := by
  simp only [test, InH3, Bool.and_eq_true, decide_eq_true_eq, nonNorm_iff, and_assoc]

/- Computed range. The test is proved equivalent to the original H3 assumptions above. -/
theorem eligible_1001_1200 :
    (List.range' 1001 200).filter test =
      [1001, 1003, 1007, 1013, 1019, 1023, 1031, 1037, 1041, 1043, 1049, 1059, 1061, 1067, 1077, 1079, 1081, 1091, 1097, 1103, 1109, 1111, 1113, 1121, 1133, 1139, 1149, 1151, 1157, 1163, 1167, 1169, 1173, 1177, 1181, 1187, 1193, 1199] := by
  decide +kernel

theorem witness_parameters :
    ∀ n ∈ ([1001, 1003, 1007, 1013, 1023, 1031, 1043, 1049, 1059, 1061, 1079, 1121, 1133, 1149, 1163, 1169, 1177, 1193, 2063, 2069, 2081, 10001] : List ℕ), InH3 n := by
  have h : ([1001, 1003, 1007, 1013, 1023, 1031, 1043, 1049, 1059, 1061, 1079, 1121, 1133, 1149, 1163, 1169, 1177, 1193, 2063, 2069, 2081, 10001] : List ℕ).all test = true := by decide +kernel
  exact fun n hn => (test_iff n).mp ((List.all_eq_true.mp h) n hn)

end NakaoEligibility
