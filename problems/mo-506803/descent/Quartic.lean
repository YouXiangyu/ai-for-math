import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace NakaoQuartic

def H {R : Type*} [CommRing R] (a b : R) := a^2-2*a*b-b^2
def K {R : Type*} [CommRing R] (a b : R) := (a-b)^2+2*b^2
def G {R : Type*} [CommRing R] (a b : R) := (a+b)^2+2*a^2
def U {R : Type*} [CommRing R] (a b : R) := a*(a+b)
def V {R : Type*} [CommRing R] (a b : R) := b*(a-b)
def J {R : Type*} [CommRing R] (a b : R) :=
  a^4+12*a^3*b-10*a^2*b^2-4*a*b^3-3*b^4

variable {R : Type*} [CommRing R]

theorem factor_KH (a b : R) :
    J a b = K a b * H a b + (4*a)^2 * V a b := by
  unfold J K H V
  ring

theorem factor_G (a b : R) :
    J a b = (4*a)^2 * U a b - G a b * (5*a^2-2*a*b+3*b^2) := by
  unfold J G U
  ring

/-- A field version for simultaneous control of all odd residual primes.
If a and b are coprime and 3 does not divide a, the exceptional point
a=0 in characteristic 3 cannot occur. -/
theorem nondegenerate {F : Type*} [Field F] (a b n d : F)
    (htwo : (2 : F) ≠ 0) (hprim : a ≠ 0 ∨ b ≠ 0)
    (hthree : a ≠ 0 ∨ (3 : F) ≠ 0) (he : J a b = n*d^2)
    (hp : K a b * H a b * G a b = 0) :
    n ≠ 0 ∧ d ≠ 0 ∧
    (K a b * H a b = 0 → ∃ r : F, r ≠ 0 ∧ n*V a b = r^2) ∧
    (G a b = 0 → ∃ r : F, r ≠ 0 ∧ n*U a b = r^2) := by
  have ha : a ≠ 0 := by
    intro hz
    have hb := hprim.resolve_left (not_not.mpr hz)
    have h3 := hthree.resolve_left (not_not.mpr hz)
    have h' : K a b * H a b * G a b = -(3 : F)*b^6 := by
      rw [hz]; unfold K H G; ring
    exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 6 hb) (h'.symm.trans hp)
  have h4 : (4 : F)*a ≠ 0 := by
    rw [show (4 : F)=2*2 by ring]
    exact mul_ne_zero (mul_ne_zero htwo htwo) ha
  have gen : ∀ t : F, t ≠ 0 → (4*a)^2*t = n*d^2 →
      n ≠ 0 ∧ d ≠ 0 ∧ ∃ r : F, r ≠ 0 ∧ n*t=r^2 := by
    intro t ht hh
    have hu : n*d^2 ≠ 0 := hh ▸ mul_ne_zero (pow_ne_zero 2 h4) ht
    have hn := (mul_ne_zero_iff.mp hu).1
    have hd : d ≠ 0 := by intro h; simp [h] at hu
    refine ⟨hn,hd,4*a*t/d,div_ne_zero (mul_ne_zero h4 ht) hd,?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hd)]
    linear_combination -t*hh
  have g1 : K a b * H a b = 0 →
      n ≠ 0 ∧ d ≠ 0 ∧ ∃ r : F, r ≠ 0 ∧ n*V a b=r^2 := by
    intro hk
    have hv : V a b ≠ 0 := by
      intro h0
      unfold V at h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · have h1 : K a b * H a b = a^4 := by rw [h0]; unfold K H; ring
        exact pow_ne_zero 4 ha (h1.symm.trans hk)
      · have h1 : K a b * H a b = -(2*a^2)^2 := by
          rw [← sub_eq_zero.mp h0]; unfold K H; ring
        exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero htwo (pow_ne_zero 2 ha))) (h1.symm.trans hk)
    apply gen _ hv
    rwa [factor_KH, hk, zero_add] at he
  have g2 : G a b = 0 →
      n ≠ 0 ∧ d ≠ 0 ∧ ∃ r : F, r ≠ 0 ∧ n*U a b=r^2 := by
    intro hg
    have hu : U a b ≠ 0 := by
      intro h0
      have h1 := (mul_eq_zero.mp h0).resolve_left ha
      unfold G at hg
      rw [h1,zero_pow (by decide : 2 ≠ 0),zero_add] at hg
      exact mul_ne_zero htwo (pow_ne_zero 2 ha) hg
    apply gen _ hu
    rwa [factor_G, hg, zero_mul, sub_zero] at he
  have hn : n ≠ 0 ∧ d ≠ 0 := by
    rcases mul_eq_zero.mp hp with h|h
    · exact ⟨(g1 h).1,(g1 h).2.1⟩
    · exact ⟨(g2 h).1,(g2 h).2.1⟩
  exact ⟨hn.1,hn.2,fun h => (g1 h).2.2,fun h => (g2 h).2.2⟩

end NakaoQuartic
