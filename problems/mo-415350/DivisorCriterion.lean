import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CubePlusOne

def quotient (k d : ℕ) : ℕ :=
  d^2 + 3*k*d + 3*k^2 + (k^3+1)/d

/-- For each positive k, testing the positive divisors of k³+1 suffices,
even though the equation places no a priori bound on x or y. -/
theorem divisor_criterion (k : ℕ) (hk : 0 < k) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ k < x ∧ x^3+1 = (x-k)*y^3) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ k^3+1 ∧ ∃ y : ℕ, 0 < y ∧ quotient k d = y^3) := by
  have expansion (d : ℕ) :
      (k+d)^3+1 = d*(d^2+3*k*d+3*k^2)+(k^3+1) := by ring
  constructor
  · rintro ⟨x,y,hx,hy,hkx,he⟩
    let d := x-k
    have hd : 0 < d := Nat.sub_pos_of_lt hkx
    have hxk : x=k+d := by dsimp [d]; omega
    change x^3+1 = d*y^3 at he
    rw [hxk, expansion] at he
    have hdc : d ∣ k^3+1 :=
      (Nat.dvd_add_iff_right (dvd_mul_right d _)).mpr (he ▸ dvd_mul_right d _)
    refine ⟨d,hd,hdc,y,hy,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hd
    unfold quotient
    rw [Nat.mul_add, Nat.mul_div_cancel' hdc]
    exact he
  · rintro ⟨d,hd,hdc,y,hy,he⟩
    refine ⟨k+d,y,by omega,hy,by omega,?_⟩
    rw [expansion, Nat.add_sub_cancel_left, ← he]
    unfold quotient
    conv_rhs => rw [Nat.mul_add,Nat.mul_div_cancel' hdc]

end CubePlusOne

#print axioms CubePlusOne.divisor_criterion
