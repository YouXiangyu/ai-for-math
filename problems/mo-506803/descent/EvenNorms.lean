import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace NakaoEvenNorm

private theorem zero_of_nonsquare {F : Type*} [Field F] {x y d : F}
    (hd : ¬ IsSquare d) (h : x ^ 2 = d * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simpa using h
  · exfalso
    apply hd
    refine ⟨x / y, ?_⟩
    field_simp
    linear_combination -h

theorem obstruction {F : Type*} [Field F] (t n u v z D : F)
    (two : (2 : F) ≠ 0) (ht : t ≠ 0) (root : 2 * t ^ 2 + 1 = 0)
    (hn : ¬ IsSquare (n * t)) (hc : ¬ IsSquare (-2 * t))
    (h₁ : (2*t^2-1)*u^2 = -(2*t^2+1)*z^2+4*n*t*D^2)
    (h₂ : (2*t^2-1)*v^2 = (6*t^2-8*t+3)*z^2-4*n*((1-t)*(2*t-1))*D^2) :
    u = 0 ∧ v = 0 ∧ z = 0 ∧ D = 0 := by
  have hU : (2*t*u)^2 = (n*t)*(2*D)^2 := by
    linear_combination h₁ + (u^2-z^2)*root
  obtain ⟨hu, hD⟩ := zero_of_nonsquare hn hU
  have dZero : D = 0 := (mul_eq_zero.mp hD).resolve_left two
  subst D
  have hV : (2*t*v)^2 = (-2*t)*(2*z)^2 := by
    linear_combination h₂ + (v^2+3*z^2)*root
  obtain ⟨hv, hz⟩ := zero_of_nonsquare hc hV
  exact ⟨(mul_eq_zero.mp hu).resolve_left (mul_ne_zero two ht),
    (mul_eq_zero.mp hv).resolve_left (mul_ne_zero two ht),
    (mul_eq_zero.mp hz).resolve_left two, rfl⟩

private instance prime67 : Fact (Nat.Prime 67) := ⟨by decide⟩

theorem fibre_1019_at_67 (u v z D : ZMod 67)
    (h₁ : (2*(-1015)^2-1)*u^2 = -(2*(-1015)^2+1)*z^2+4*1019*(-1015)*D^2)
    (h₂ : (2*(-1015)^2-1)*v^2 =
      (6*(-1015)^2-8*(-1015)+3)*z^2-4*1019*((1-(-1015))*(2*(-1015)-1))*D^2) :
    u = 0 ∧ v = 0 ∧ z = 0 ∧ D = 0 := by
  apply obstruction (-1015) 1019 u v z D (by decide) (by decide) (by decide) _ _ h₁ h₂
  · change ¬ ∃ x : ZMod 67, _ = x * x
    decide
  · change ¬ ∃ x : ZMod 67, _ = x * x
    decide

theorem numerical_checks :
    2 * ((-1015) : ℤ)^2 + 1 = 67^2 * 459 ∧ ¬ (67 : ℤ) ∣ 459 ∧
      4 * (-1015 : ZMod 67) - 3 = 15^2 ∧ (-1015 : ZMod 67) = 58657 * 30^2 := by
  decide +kernel

end NakaoEvenNorm
