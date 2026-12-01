import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Factorization.Basic

namespace A386430Check

noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}
noncomputable def shift (n : ℕ) : ℕ := n.factorization.prod (fun p e => (nextPrime p) ^ e)

def listedBy (restrictOdd : Bool) (k : ℕ) : Prop :=
  Odd k ∧ ∀ p : ℕ, p.Prime → (restrictOdd = false ∨ Odd p) →
    p ∣ ArithmeticFunction.sigma 1 k → ¬p ∣ shift k →
      k.factorization p = (ArithmeticFunction.sigma 1 k).factorization p

private theorem next_three : nextPrime 3 = 5 := by
  apply le_antisymm (Nat.sInf_le (show 5 ∈ {q : ℕ | 3 < q ∧ q.Prime} from by decide))
  apply le_csInf ⟨5, by decide⟩
  rintro q ⟨hq,hp⟩
  by_contra! h
  interval_cases q
  norm_num at hp

private theorem sigma_three : ArithmeticFunction.sigma 1 3 = 4 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private theorem shift_three : shift 3 = 5 := by
  simp [shift, Nat.prime_three.factorization, next_three]

/-- The posted index belongs under the odd-prime definition, and the old definition excludes it. -/
theorem three_distinguishes : listedBy true 3 ∧ ¬ listedBy false 3 := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro p hp hodd hd _
    simp only [Bool.true_eq_false, false_or] at hodd
    rw [sigma_three] at hd
    have hd2 : p ∣ 2 := by
      rcases hp.dvd_mul.mp (show p ∣ 2 * 2 from hd) with h | h <;> exact h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
    exact ((by decide : ¬Odd 2) hodd).elim
  · intro h
    have bad := h.2 2 Nat.prime_two (Or.inl rfl)
      (by rw [sigma_three]; decide) (by rw [shift_three]; decide)
    rw [sigma_three] at bad
    have hpos := Nat.prime_two.factorization_pos_of_dvd (n := 4) (by decide) (by decide)
    simp only [Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by decide : 2 ≠ 3)] at bad
    omega

end A386430Check

#print axioms A386430Check.three_distinguishes
