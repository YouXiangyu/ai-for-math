import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace NakaoBranch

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

private lemma both_even (x y : ℤ) (eq : (x^2+y^2)%4=0) :
    2 ∣ x ∧ 2 ∣ y := by
  have := parity x
  have := parity y
  omega

private lemma all_even {x y z w m : ℤ}
    (hp : x^2+y^2 = (z-w)^2+w^2)
    (he : 2*m^2 = (4*x^2-z^2-2*w^2)^2+2*(2*z*w)^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  let k := 4*x^2-z^2-2*w^2
  let t := 2*z*w
  have h : 2*m^2 = k^2 + 2*t^2 := he
  have ht : t%2=0 := by unfold t; rw [mul_assoc]; omega
  have h1 := parity t
  have h2 := residues k
  have h3 := parity m
  have hk : k%4=0 := by omega
  unfold k at hk
  have hz := parity z
  have hw := parity w
  have ez : 2 ∣ z := by omega
  have ew : 2 ∣ w := by omega
  have hd := parity (z-w)
  obtain ⟨ex,ey⟩ := both_even x y (by omega)
  exact ⟨ex,ey,ez,ew⟩

private lemma descend (N : ℕ) (x y z w m : ℤ)
    (hb : x.natAbs+y.natAbs+z.natAbs+w.natAbs ≤ N)
    (hp : x^2+y^2 = (z-w)^2+w^2)
    (he : 2*m^2 = (4*x^2-z^2-2*w^2)^2+2*(2*z*w)^2) :
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  induction N using Nat.strong_induction_on generalizing x y z w m with
  | h N ih =>
    by_cases hn : N = 0
    · omega
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := all_even hp he
    have h8 : 8 ∣ m^2 := by
      refine ⟨(4*a^2-c^2-2*d^2)^2+2*(2*c*d)^2,?_⟩
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      rw [he]
      ring
    have hm := residues m
    obtain ⟨e,rfl⟩ : 4 ∣ m := by omega
    have hp' : a^2+b^2 = (c-d)^2+d^2 := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination hp
    have he' : 2*e^2 = (4*a^2-c^2-2*d^2)^2+2*(2*c*d)^2 := by
      apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide)
      linear_combination he
    have hlt : a.natAbs+b.natAbs+c.natAbs+d.natAbs < N := by omega
    have hh := ih _ hlt a b c d e le_rfl hp' he'
    omega

theorem no_joint_square (x y z w m : ℤ)
    (hp : x^2+y^2 = (z-w)^2+w^2)
    (he : 2*m^2 = (4*x^2-z^2-2*w^2)^2+2*(2*z*w)^2) :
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
    (hp : x^2+y^2 = (z-w)^2+w^2)
    (he : 2*m^2 = (4*x^2-z^2-2*w^2)^2+2*(2*z*w)^2) :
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
  have hP : X^2+Y^2 = (Z-W)^2+W^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hx,hy,hz,hw]
    linear_combination (d : ℚ)^2 * hp
  have hE : 2*M^2 = (4*X^2-Z^2-2*W^2)^2+2*(2*Z*W)^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hx,hz,hw,hm, Nat.cast_pow]
    linear_combination (d : ℚ)^4 * he
  obtain ⟨hX,hY,hZ,hW⟩ := no_joint_square X Y Z W M hP hE
  simp only [hX,hY,hZ,hW,Int.cast_zero] at hx hy hz hw
  exact ⟨(mul_eq_zero.mp hx.symm).resolve_left hd, (mul_eq_zero.mp hy.symm).resolve_left hd,
    (mul_eq_zero.mp hz.symm).resolve_left hd, (mul_eq_zero.mp hw.symm).resolve_left hd⟩

/-- In the t=(k+1)/(k-1) coordinate the discriminant of a quadratic
    change splitting the Gaussian conditions has coefficients -x²,B,-y².
    Its value at 1-sqrt(-2) cannot have norm twice a square. -/
theorem branch_obstruction (x y B u v m : ℚ)
    (h : 3*x^2-B+y^2 = u^2+2*v^2)
    (h' : 2*x^2-B = 2*u*v)
    (norm : (x^2+B-y^2)^2+2*(2*x^2-B)^2=2*m^2) :
    x=0 ∧ y=0 ∧ B=0 := by
  have hp : x^2+y^2=(u-v)^2+v^2 := by linear_combination h - h'
  have eq : x^2+B-y^2=4*x^2-u^2-2*v^2 := by linarith
  rw [eq,h'] at norm
  obtain ⟨hx,hy,hu,hv⟩ := no_joint_square_rat x y u v m hp norm.symm
  rw [hx,hu,hv] at h'
  exact ⟨hx,hy,by linarith⟩

end NakaoBranch
#print axioms NakaoBranch.branch_obstruction
