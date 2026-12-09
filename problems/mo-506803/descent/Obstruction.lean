import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace NakaoObstruction

private lemma residues (u : ℤ) :
    (u % 8 = 0 ∧ u^2 % 32 = 0) ∨
    (u % 8 = 4 ∧ u^2 % 32 = 16) ∨
    (u % 4 = 2 ∧ u^2 % 32 = 4) ∨
    (u % 2 = 1 ∧ u^2 % 8 = 1) := by
  have hh : u^2 = (u%8)^2 + 16*(u/8)*(u%8) + 64*(u/8)^2 := by
    calc
      _ = (u%8 + 8*(u/8))^2 := by rw [Int.emod_add_mul_ediv]
      _ = _ := by ring
  have h0 : 0 ≤ u%8 := by omega
  have h8 : u%8 < 8 := by omega
  interval_cases hr : u%8 <;> norm_num at hh <;> omega

private lemma parity (u : ℤ) :
    (u % 2 = 0 ∧ u^2 % 4 = 0) ∨ (u % 2 = 1 ∧ u^2 % 8 = 1) := by
  have := residues u
  omega

private lemma conditions {k g m : ℤ} (he : 2*m^2 = 4*k*g - (k-g)^2) :
    (k+g)%4 = 0 ∧ ((k-g)%8 = 0 → (k+g)%8 = 0) := by
  have h : (k+g)^2 = 2*m^2 + 2*(k-g)^2 := by linear_combination -he
  have h1 := residues (k+g)
  have h2 := residues (k-g)
  have h3 := residues m
  omega

private lemma all_even {x y z w m : ℤ} (hp : x*y = -(z*w))
    (he : 2*m^2 = 4*(x^2-2*y^2)*(z^2-2*w^2) - ((x^2-2*y^2)-(z^2-2*w^2))^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  obtain ⟨hs,hd⟩ := conditions he
  have hx := parity x
  have hy := parity y
  have hz := parity z
  have hw := parity w
  have h1 : x%2=1 → z%2=1 → y%2=w%2 := by
    intro a b
    have hxy : x*y % 2 = z*w % 2 := by omega
    rw [Int.mul_emod, Int.mul_emod z, a, b, one_mul, one_mul] at hxy
    omega
  have h2 : y%2=1 → w%2=1 → x^2%8=z^2%8 := by
    intro a b
    have hxy : x^2*y^2 % 8 = z^2*w^2 % 8 := by rw [← mul_pow, ← mul_pow, hp, neg_sq]
    rw [Int.mul_emod, Int.mul_emod (z^2), show y^2%8=1 by omega,
      show w^2%8=1 by omega, mul_one, mul_one] at hxy
    omega
  omega

private lemma descend (N : ℕ) (x y z w m : ℤ)
    (hb : x.natAbs+y.natAbs+z.natAbs+w.natAbs ≤ N)
    (hp : x*y = -(z*w))
    (he : 2*m^2 = 4*(x^2-2*y^2)*(z^2-2*w^2) - ((x^2-2*y^2)-(z^2-2*w^2))^2) :
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  induction N using Nat.strong_induction_on generalizing x y z w m with
  | h N ih =>
    by_cases hn : N = 0
    · omega
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := all_even hp he
    have h8 : 8 ∣ m^2 := by
      refine ⟨4*(a^2-2*b^2)*(c^2-2*d^2) - ((a^2-2*b^2)-(c^2-2*d^2))^2,?_⟩
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      rw [he]
      ring
    have hm := residues m
    obtain ⟨e,rfl⟩ : 4 ∣ m := by omega
    have hp' : a*b = -(c*d) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination hp
    have he' : 2*e^2 = 4*(a^2-2*b^2)*(c^2-2*d^2) - ((a^2-2*b^2)-(c^2-2*d^2))^2 := by
      apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide)
      linear_combination he
    have hlt : a.natAbs+b.natAbs+c.natAbs+d.natAbs < N := by omega
    have hh := ih _ hlt a b c d e le_rfl hp' he'
    omega

theorem no_joint_square (x y z w m : ℤ)
    (hp : x*y = -(z*w))
    (he : 2*m^2 = 4*(x^2-2*y^2)*(z^2-2*w^2) - ((x^2-2*y^2)-(z^2-2*w^2))^2) :
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 :=
  descend _ x y z w m le_rfl hp he


private lemma clear_one (x : ℚ) {d : ℕ} (h : x.den ∣ d) :
    ∃ a : ℤ, (a : ℚ) = d*x := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(k : ℤ)*x.num, ?_⟩
  push_cast
  have hh : (x.num : ℚ) = x*x.den :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  rw [hh]
  ring

theorem no_joint_square_rat (x y z w m : ℚ)
    (hp : x*y = -(z*w))
    (he : 2*m^2 = 4*(x^2-2*y^2)*(z^2-2*w^2) - ((x^2-2*y^2)-(z^2-2*w^2))^2) :
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  let d := x.den*y.den*z.den*w.den*m.den
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero x.den_ne_zero y.den_ne_zero) z.den_ne_zero) w.den_ne_zero) m.den_ne_zero
  obtain ⟨X,hx⟩ := clear_one x (d:=d) (by unfold d; repeat' first | exact dvd_mul_right _ _ | apply dvd_mul_of_dvd_left)
  obtain ⟨Y,hy⟩ := clear_one y (d:=d) (by unfold d; repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  obtain ⟨Z,hz⟩ := clear_one z (d:=d) (by unfold d; repeat' first | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  obtain ⟨W,hw⟩ := clear_one w (d:=d) (by unfold d; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨M,hm⟩ := clear_one m (d:=d^2) (dvd_pow (by unfold d; exact dvd_mul_left _ _) (by decide))
  have hP : X*Y = -(Z*W) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hx,hy,hz,hw]
    linear_combination (d : ℚ)^2 * hp
  have hE : 2*M^2 = 4*(X^2-2*Y^2)*(Z^2-2*W^2) - ((X^2-2*Y^2)-(Z^2-2*W^2))^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hx,hy,hz,hw,hm, Nat.cast_pow]
    linear_combination (d : ℚ)^4 * he
  obtain ⟨hX,hY,hZ,hW⟩ := no_joint_square X Y Z W M hP hE
  simp only [hX,hY,hZ,hW,Int.cast_zero] at hx hy hz hw
  exact ⟨(mul_eq_zero.mp hx.symm).resolve_left hd, (mul_eq_zero.mp hy.symm).resolve_left hd,
    (mul_eq_zero.mp hz.symm).resolve_left hd, (mul_eq_zero.mp hw.symm).resolve_left hd⟩

/-- Write J = A*a²+B*a*b+C*b². At K=0 substitute (a,b)=(1+δ,1),
at G=0 substitute (1,δ−1), with δ²=−2. At H=0 substitute (1+ε,1)
with ε²=2. These are exactly the real and radical coefficients of
J/V, J/U and J/V being squares in those three quadratic fields. -/
theorem no_quadratic_identity (A B C x y z w u v : ℚ)
    (hk : 2*A+B=x^2-2*y^2) (hk' : A-B-C=4*x*y)
    (hg : B-2*C=z^2-2*w^2) (hg' : -A+B+C=4*z*w)
    (hh : 2*A+B=u^2+2*v^2) (hh' : 3*A+B+C=4*u*v) :
    A=0 ∧ B=0 ∧ C=0 := by
  have hp : x*y = -(z*w) := by linarith
  have hx : x^2-2*y^2 = u^2+2*v^2 := hk.symm.trans hh
  have hz : z^2-2*w^2 = 3*(u^2+2*v^2)-8*u*v := by linarith
  obtain ⟨hx0,hy0,hz0,hw0⟩ := no_joint_square_rat x y z w (2*(u^2-2*v^2)) hp
    (by rw [hx,hz]; ring)
  rw [hx0,hy0] at hk hk'
  rw [hz0,hw0] at hg
  exact ⟨by linarith, by linarith, by linarith⟩

end NakaoObstruction
