import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace NakaoExplicit

private theorem exclude_norm (n m : ℕ)
    (localTest : ∀ x y : ZMod m, (n : ZMod m) ≠ 3 * x ^ 2 + y ^ 2) :
    ¬ ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  rintro ⟨p, q, h⟩
  apply localTest (p : ZMod m) (q : ZMod m)
  simpa using congrArg (Int.castRingHom (ZMod m)) h

set_option maxRecDepth 10000 in
theorem parameter_1151 :
    Squarefree (1151 : ℕ) ∧ Nat.Coprime 1151 290 ∧ 1000 < (1151 : ℕ) ∧
      ¬ ∃ p q : ℤ, (1151 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  exact ⟨by decide +kernel, by decide, by decide, exclude_norm 1151 3 (by decide)⟩

theorem point_1151 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (1151 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨495394103300299489671, 359112339561151825750,
    276825610300094243587, 13293019390032218681, ?_, ?_⟩ <;> norm_num

set_option maxRecDepth 10000 in
theorem parameter_154187 :
    Squarefree (154187 : ℕ) ∧ Nat.Coprime 154187 290 ∧ 1000 < (154187 : ℕ) ∧
      ¬ ∃ p q : ℤ, (154187 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  exact ⟨by decide +kernel, by decide, by decide, exclude_norm 154187 3 (by decide)⟩

theorem point_154187 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (154187 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨2781, 821, 6002, 13, ?_, ?_⟩ <;> norm_num

set_option maxRecDepth 10000 in
theorem parameter_1077 :
    Squarefree (1077 : ℕ) ∧ Nat.Coprime 1077 290 ∧ 1000 < (1077 : ℕ) ∧
      ¬ ∃ p q : ℤ, (1077 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  exact ⟨by decide +kernel, by decide, by decide, exclude_norm 1077 9 (by decide)⟩

theorem point_1077 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (1077 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨53347632166704569, 19951725043411157,
    6828178854346832, 1373668736913171, ?_, ?_⟩ <;> norm_num

set_option maxRecDepth 10000 in
theorem parameter_1187 :
    Squarefree (1187 : ℕ) ∧ Nat.Coprime 1187 290 ∧ 1000 < (1187 : ℕ) ∧
      ¬ ∃ p q : ℤ, (1187 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  exact ⟨by decide +kernel, by decide, by decide, exclude_norm 1187 3 (by decide)⟩

theorem point_1187 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (1187 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨14181243078833089615711114174562682561031,
    1714081485182340418892513728638875547351,
    34427344541927628193480931294220350520482,
    846258433228003925543317570387363468033, ?_, ?_⟩ <;> norm_num

end NakaoExplicit
