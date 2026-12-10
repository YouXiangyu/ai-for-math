import Mathlib.Tactic.Ring

namespace NakaoEisensteinSection

theorem point_on_jacobian (n s : ℚ) :
    let a := 3*n
    let b := n-4*s^2
    let U := a*(a+b)
    let V := b*(a-b)
    let H := a^2-2*a*b-b^2
    let K := H+4*b^2
    let G := 4*a^2-H
    let X := -36*n^3*V
    let Y := 36*n^3*s*V*H
    X+n*U*K = 36*n^2*s^2*H ∧ X+n*V*G = -n*V*H ∧
      Y^2 = X*(X+n*U*K)*(X+n*V*G) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem plane_identity (s w : ℚ) :
    (s+w)^4+(w-s)^4+(2*w)^4 = 2*(s^2+3*w^2)^2 := by ring

theorem isogeny_coordinates (A B t y : ℚ)
    (he : y^2 = t*(t^2-2*(A-2*B)*t+A^2)) :
    y^2-4*B*t^2=t*(t-A)^2 ∧
    y^2+4*(A-B)*t^2=t*(t+A)^2 := by
  rw [he]
  constructor <;> ring

theorem K_identity (n s : ℚ) :
    let a := 3*n
    let b := n-4*s^2
    let V := b*(a-b)
    let K := (a-b)^2 + 2*b^2
    6*(2*s^2*V+n*b^2)=b*K ∧ K=6*(n^2+8*s^4) := by
  dsimp
  constructor <;> ring

theorem restricted_identities (n x y : ℚ) :
    let W := y^2+n*x^2
    let T := y^2-n*x^2
    let a := 3*W^2
    let b := W^2-16*n*x^2*y^2
    let P := a+b
    P=4*T^2 ∧ n*a*P=12*n*(W*T)^2 ∧ 4*a-3*P=48*n*x^2*y^2 ∧
      (2*a-P)^2+P*(4*a-3*P)=2*(a^2-2*a*b-b^2) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end NakaoEisensteinSection
