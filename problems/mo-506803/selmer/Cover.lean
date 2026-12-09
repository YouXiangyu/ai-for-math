import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
An integral form of the split 2-covering on the Nakao pencil.
Only the algebra of the covering and the change of variables are used here.
The Selmer and arithmetic results in the notes are external to this file.
-/
namespace NakaoCover

def H (a b : ℤ) := a^2-2*a*b-b^2
def K (a b : ℤ) := a^2-2*a*b+3*b^2
def G (a b : ℤ) := 3*a^2+2*a*b+b^2
def U (a b : ℤ) := a*(a+b)
def V (a b : ℤ) := b*(a-b)

theorem roots (a b : ℤ) : U a b * K a b - V a b * G a b = H a b ^ 2 := by
  unfold U V G H K
  ring

def Represents (n : ℤ) : Prop :=
  ∃ x y z d : ℤ, d ≠ 0 ∧ x^4+y^4+z^4 = 2*n^2*d^4

/-- Intersection corresponding to the class (-UV, nUH, -nVH).
    The nonzero coordinates need not be prescribed in advance. -/
def Cover (n a b : ℤ) : Prop :=
  ∃ r v u z : ℤ, (r ≠ 0 ∨ v ≠ 0 ∨ u ≠ 0 ∨ z ≠ 0) ∧
    -U a b * V a b * r^2 + n * U a b * K a b * z^2 = n * U a b * H a b * v^2 ∧
    -U a b * V a b * r^2 + n * V a b * G a b * z^2 = -n * V a b * H a b * u^2

lemma collapse (a b n z r : ℤ) :
    (U a b*r^2 - n*G a b*z^2)^2 +
    6*(U a b*r^2 - n*G a b*z^2)*(n*K a b*z^2 - V a b*r^2) +
    (n*K a b*z^2 - V a b*r^2)^2 + 8*(n*H a b)^2*z^4 = (H a b)^2*r^4 := by
  unfold U V G H K
  ring

theorem from_cover {n a b : ℤ} (hn : n ≠ 0) (hnz : U a b ≠ 0)
    (hv : V a b ≠ 0) (hh : H a b ≠ 0) (sol : Cover n a b) : Represents n := by
  obtain ⟨r,v,u,z,h0,e1,e2⟩ := sol
  have hu' : n*H a b*u^2=U a b*r^2-n*G a b*z^2 := by
    apply mul_left_cancel₀ hv
    linear_combination e2
  have hv' : n*H a b*v^2=n*K a b*z^2-V a b*r^2 := by
    apply mul_left_cancel₀ hnz
    linear_combination -e1
  have e := collapse a b n z r
  rw [← hu', ← hv'] at e
  have quartic : (n*(u+v))^4 + (n*(u-v))^4 + (2*n*z)^4 = 2*n^2*r^4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    linear_combination 2*n^2*e
  refine ⟨_,_,_,r,?_,quartic⟩
  intro hr
  rw [hr] at quartic
  have pa : 0 ≤ (n*(u+v))^4 := by positivity
  have pb : 0 ≤ (n*(u-v))^4 := by positivity
  have pc : 0 ≤ (2*n*z)^4 := by positivity
  have ha : (n*(u+v))^4=0 := by linarith only [quartic,pa,pb,pc]
  have hb : (n*(u-v))^4=0 := by linarith only [quartic,pa,pb,pc]
  have hc : (2*n*z)^4=0 := by linarith only [quartic,pa,pb,pc]
  have h1 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ha)).resolve_left hn
  have h2 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hb)).resolve_left hn
  have h3 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hc)).resolve_left (mul_ne_zero (by decide) hn)
  omega

lemma sq_ratio {n d t : ℤ} (hd : d ≠ 0) (h : n*d^2=t^2) : IsSquare n := by
  apply Rat.isSquare_intCast_iff.mp
  rw [isSquare_iff_exists_sq]
  refine ⟨(t:ℚ)/d,?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (show (d:ℚ) ≠ 0 by exact_mod_cast hd))]
  exact_mod_cast h

lemma good_H (a b : ℤ) (hb : b ≠ 0) : H a b ≠ 0 := by
  intro he
  unfold H at he
  have hs := sq_ratio (n:=2) (t:=a-b) hb (by linarith)
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hs
  by_cases h : x ≤ -2
  · nlinarith
  by_cases h' : 2 ≤ x
  · nlinarith
  have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num at hx

lemma orient {x y z W : ℤ} (hw : 0 < W) (ns : ¬IsSquare W)
    (eq : x^4+y^4+z^4=2*W^2) :
    ∃ X Y : ℤ, X^4+Y^4+z^4=2*W^2 ∧ z^2-(X-Y)^2 ≠ 0 := by
  by_cases h : z^2-(x-y)^2 = 0
  · refine ⟨x,-y,by rw [show (-y)^4=y^4 by ring]; exact eq,?_⟩
    intro h'
    have hxy : x*y=0 := by linarith
    have hz : z^2=x^2+y^2 := by linarith
    have he : 2*W^2=2*(z^2)^2 := by
      linear_combination -eq - (z^2+x^2+y^2)*hz - 2*(x*y)*hxy
    have he' : W=z^2 := by nlinarith [sq_nonneg z]
    exact ns ((isSquare_iff_exists_sq _).mpr ⟨z,he'⟩)
  exact ⟨x,y,eq,h⟩

lemma slope_pos {x y z W : ℤ} (hw : 0 < W) (ns : ¬IsSquare W)
    (eq : x^4+y^4+z^4=2*W^2) :
    0 < x^2+y^2+z^2+2*W + (z^2-(x-y)^2) := by
  have dom : 2*(W^2-(x*y)^2)=(x^2-y^2)^2+z^4 := by
    linear_combination -eq
  have bnd : -W ≤ x*y := by nlinarith [sq_nonneg (x^2-y^2),show 0 ≤ z^4 by positivity]
  by_contra h
  have h0 : W = -(x*y) := by nlinarith [sq_nonneg z]
  have hs : x^2=y^2 := by nlinarith [show 0 ≤ z^4 by positivity]
  have hfin : W^2=(x^2)^2 := by
    rw [h0]
    linear_combination -x^2*hs
  have he : W=x^2 := by nlinarith [sq_nonneg x]
  exact ns ((isSquare_iff_exists_sq _).mpr ⟨x,he⟩)

set_option maxHeartbeats 2500000 in
lemma specialize {x y z W : ℤ} (eq : x^4+y^4+z^4=2*W^2) :
    let a := x^2+y^2+z^2+2*W
    let b := z^2-(x-y)^2
    H a b * (x+y)^2 = -G a b * z^2 + 4*W*U a b ∧
    H a b * (x-y)^2 = K a b * z^2 - 4*W*V a b := by
  dsimp only [H,G,K,U,V]
  constructor
  · linear_combination 2*(4*W+x^2+2*x*y+y^2+3*z^2)*eq
  · linear_combination 2*(x-y-z)*(x-y+z)*eq

theorem exact_criterion {n : ℤ} (hn : 0 < n) (ns : ¬ IsSquare n) :
    Represents n ↔ ∃ a b : ℤ, U a b ≠ 0 ∧ V a b ≠ 0 ∧ H a b ≠ 0 ∧ Cover n a b := by
  constructor
  · rintro ⟨x,y,z,d,hd,eq⟩
    let W := n*d^2
    have hw : 0 < W := by unfold W; positivity
    have nsW : ¬ IsSquare W := by
      intro hW
      obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hW
      exact ns (sq_ratio hd ht)
    have eq' : x^4+y^4+z^4=2*W^2 := eq.trans (by unfold W; ring)
    obtain ⟨X,Y,hq,hb⟩ := orient hw nsW eq'
    let a := X^2+Y^2+z^2+2*W
    let b := z^2-(X-Y)^2
    have ha : 0 < a := by unfold a; positivity
    have hsum : 0 < a+b := slope_pos hw nsW hq
    have hdiff : 0 < a-b := by
      unfold a b
      nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg (X-Y)]
    refine ⟨a,b,mul_ne_zero ha.ne' hsum.ne',mul_ne_zero hb hdiff.ne',good_H a b hb,
      2*n*d, X-Y, X+Y, z, Or.inl (by positivity), ?_, ?_⟩
    · have he : H a b * (X-Y)^2=K a b*z^2-4*(n*d^2)*V a b := (specialize hq).2
      linear_combination -n*(U a b)*he
    · have he : H a b * (X+Y)^2= -G a b*z^2+4*(n*d^2)*U a b := (specialize hq).1
      linear_combination n*(V a b)*he
  · rintro ⟨a,b,hu,hv,hh,sol⟩
    exact from_cover hn.ne' hu hv hh sol

end NakaoCover
#print axioms NakaoCover.exact_criterion
