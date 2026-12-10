import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace NakaoExplicit

set_option maxRecDepth 10000 in
theorem parameter_1151 :
    Squarefree (1151 : ℕ) ∧ Nat.Coprime 1151 290 ∧ 1000 < (1151 : ℕ) ∧
      ¬ ∃ p q : ℤ, (1151 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_⟩
  rintro ⟨p, q, h⟩
  have hmod :
      (1151 : ZMod 3) = 3 * (p : ZMod 3) ^ 2 + (q : ZMod 3) ^ 2 := by
    simpa using congrArg (Int.castRingHom (ZMod 3)) h
  exact (by decide : ∀ x y : ZMod 3, (1151 : ZMod 3) ≠ 3 * x ^ 2 + y ^ 2)
    (p : ZMod 3) (q : ZMod 3) hmod

theorem point_1151 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (1151 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨495394103300299489671, 359112339561151825750,
    276825610300094243587, 13293019390032218681, ?_, ?_⟩ <;> norm_num

set_option maxRecDepth 10000 in
theorem parameter_154187 :
    Squarefree (154187 : ℕ) ∧ Nat.Coprime 154187 290 ∧ 1000 < (154187 : ℕ) ∧
      ¬ ∃ p q : ℤ, (154187 : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_⟩
  rintro ⟨p, q, h⟩
  have hmod :
      (154187 : ZMod 3) = 3 * (p : ZMod 3) ^ 2 + (q : ZMod 3) ^ 2 := by
    simpa using congrArg (Int.castRingHom (ZMod 3)) h
  exact (by decide : ∀ x y : ZMod 3, (154187 : ZMod 3) ≠ 3 * x ^ 2 + y ^ 2)
    (p : ZMod 3) (q : ZMod 3) hmod

theorem point_154187 :
    ∃ A B C D : ℤ, D ≠ 0 ∧
      A ^ 4 + B ^ 4 + C ^ 4 = 2 * (154187 : ℤ) ^ 2 * D ^ 4 := by
  refine ⟨2781, 821, 6002, 13, ?_, ?_⟩ <;> norm_num

end NakaoExplicit
