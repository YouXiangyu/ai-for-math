import Mathlib.Tactic

namespace NakaoContraction

def a (r w : ℝ) := -(r^2+2+2*w)
def b (r : ℝ) := r*(r+2)
def U (r w : ℝ) := a r w * (a r w + b r)
def H (r w : ℝ) := (a r w)^2 - 2*a r w*b r - (b r)^2
private def P (r w : ℝ) := r^4-r^3+2*r^2*w+2*r^2+4*w+4
private def Q (r w : ℝ) := r^3*(r-3)+2*w*(r^2-2*r-2)-4

private theorem first_identity (r w : ℝ) (h : 2*w^2 = 2+r^4) :
    4*U r w-r^2*H r w = -4*(r-1)*(r+2)*P r w := by
  unfold U H a b P
  linear_combination -2*(r-2)*(r+2)*h

private theorem second_identity (r w : ℝ) (h : 2*w^2 = 2+r^4) :
    4*U r w-(2-r)^2*H r w = -4*r*(r-1)*Q r w := by
  unfold U H a b Q
  linear_combination -2*r*(r-4)*h

private theorem pos_P (r w : ℝ) (hw : 0 < w) : 0 < P r w := by
  have e : P r w = r^2*((r-1/2)^2 + 7/4 + 2*w) + 4*w+4 := by
    unfold P
    ring
  rw [e]
  positivity

private theorem neg_Q (r w : ℝ) (hr : 0 < r) (hw : 0 < w) (hr2 : r < 2) :
    Q r w < 0 := by
  have h₁ : r^3*(r-3) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have h₂ : r*(r-2) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
  have h₃ : r^2-2*r-2 < 0 := by linarith [show r^2-2*r=r*(r-2) by ring]
  have h₄ := mul_neg_of_pos_of_neg (by positivity : 0 < 2*w) h₃
  unfold Q
  linarith

private theorem lt_of_sq (x y : ℝ) (hy : 0 ≤ y) (hs : x^2 < y^2) : x < y := by
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ x+y)
  nlinarith

private theorem left_neg {x y : ℝ} (hy : 0 < y) (h : x*y < 0) : x < 0 := by
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg hn hy.le)) h

theorem positive_denominator (r w : ℝ) (hr : 0 < r) (hw : 0 < w)
    (curve : 2*w^2 = 2+r^4) : 0 < H r w := by
  have hrw : r^2 / 2 < w := lt_of_sq _ _ hw.le (by nlinarith [sq_nonneg (r^2)])
  have hab : a r w < -(b r) := by unfold a b; nlinarith [sq_nonneg (r-1)]
  have hb : 0 < b r := by unfold b; positivity
  have h₁ : 0 < (-(a r w)-b r)*(-(a r w)+b r) := by
    apply mul_pos <;> linarith
  have h₂ : a r w*b r < 0 := mul_neg_of_neg_of_pos (by linarith) hb
  unfold H
  nlinarith only [h₁,h₂]

theorem contracts (r w s : ℝ) (hr : 0 < r) (hne : r ≠ 1) (hw : 0 < w)
    (curve : 2*w^2 = 2+r^4) (hs : 0 < s) (step : s^2*H r w = 4*U r w) :
    |s-1| < |r-1| := by
  have hH := positive_denominator r w hr hw curve
  have hp := pos_P r w hw
  have i₁ : (s^2-r^2)*H r w = -4*(r-1)*(r+2)*P r w := by
    linear_combination step + first_identity r w curve
  have i₂ : (s^2-(2-r)^2)*H r w = -4*r*(r-1)*Q r w := by
    linear_combination step + second_identity r w curve
  rcases lt_or_gt_of_ne hne with h | h
  · have hp₁ : 0 < -4*(r-1)*(r+2)*P r w := by
      have hx : 0 < -4*(r-1) := mul_pos_of_neg_of_neg (by norm_num) (by linarith)
      exact mul_pos (mul_pos hx (by linarith)) hp
    have hq := neg_Q r w hr hw (by linarith)
    have hp₂ : -4*r*(r-1)*Q r w < 0 := by
      apply mul_neg_of_pos_of_neg _ hq
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) hr) (by linarith)
    rw [← i₁] at hp₁
    rw [← i₂] at hp₂
    have lo := lt_of_sq r s hs.le (by linarith [(mul_pos_iff_of_pos_right hH).mp hp₁])
    have hi := lt_of_sq s (2-r) (by linarith) (by linarith [left_neg hH hp₂])
    rw [abs_of_neg (by linarith : r-1 < 0),abs_lt]
    constructor <;> linarith
  · have hp₁ : -4*(r-1)*(r+2)*P r w < 0 := by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by linarith)) hp
    rw [← i₁] at hp₁
    have hi := lt_of_sq s r hr.le (by linarith [left_neg hH hp₁])
    have lo : 2-r < s := by
      by_cases h2 : r < 2
      · have hq := neg_Q r w hr hw h2
        have hp₂ : 0 < -4*r*(r-1)*Q r w := by
          exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (by norm_num) hr) (by linarith)) hq
        rw [← i₂] at hp₂
        apply lt_of_sq _ _ hs.le
        linarith [(mul_pos_iff_of_pos_right hH).mp hp₂]
      · linarith
    rw [abs_of_pos (by linarith : 0 < r-1),abs_lt]
    constructor <;> linarith

end NakaoContraction
