import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt

namespace NakaoReverse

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


theorem case_1041 : InH3 1041 ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*(1041 : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), 337539931, 1623109715, 1765723508, 52665639, by decide, by decide +kernel⟩

theorem case_1081 : InH3 1081 ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*(1081 : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), 6924, 25795, 49259, 1283, by decide, by decide +kernel⟩

theorem case_1091 : InH3 1091 ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*(1091 : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), 16187115, 119411402, 306151573, 7838837, by decide, by decide +kernel⟩

theorem case_1113 : InH3 1113 ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*(1113 : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), 185831, 564848, 709913, 19483, by decide, by decide +kernel⟩

theorem case_1173 : InH3 1173 ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*(1173 : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), 1577269, 8769127, 11942312, 312547, by decide, by decide +kernel⟩

end NakaoReverse
