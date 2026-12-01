import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Polynomial AdjoinRoot

namespace LeylandPolynomial

/-- The norm-of-a-root argument follows the pattern of mathlib's
`X_pow_sub_C_irreducible_of_prime`; here a valuation supplies a coprimality
test valid for the composite exponent six. -/
theorem binomial_irreducible (b : ℕ) (hb : b.Coprime 6) :
    Irreducible (X ^ 6 - C (-(6 : ℚ)^b)) := by
  let a : ℚ := -(6 : ℚ)^b
  change Irreducible (X ^ 6 - C a)
  have hu : ¬ IsUnit (X^6-C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C (by decide : 0 < 6)]
    norm_num
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu
    (X_pow_sub_C_ne_zero (by decide : 0 < 6) a)
  have hnorm : (Algebra.norm ℚ (AdjoinRoot.root g))^6 = a^g.natDegree := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdvd (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub,eval₂_pow,eval₂_C,eval₂_X,sub_eq_zero] at h
    rw [← map_pow,h,← AdjoinRoot.algebraMap_eq,Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank,powerBasis_dim hg.ne_zero]
  have hv := congrArg (padicValRat 2) hnorm
  have h6 : padicValRat 2 (6 : ℚ) = 1 := by
    rw [show (6 : ℚ) = 2*3 by norm_num, padicValRat.mul (by norm_num) (by norm_num)]
    have h2 := padicValRat.self (p := 2) (by decide)
    have h3 := padicValRat.of_nat (p := 2) (n := 3)
    norm_num [padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] at h3
    norm_num at h2
    linarith
  simp only [padicValRat.pow, a, padicValRat.neg, h6, mul_one] at hv
  have hdz : (6 : ℤ) ∣ (g.natDegree : ℤ) * b :=
    ⟨_, hv.symm⟩
  have hdn : 6 ∣ g.natDegree * b := by exact_mod_cast hdz
  have hd : 6 ∣ g.natDegree := hb.symm.dvd_of_dvd_mul_right hdn
  have hpos := natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)
  have hle := (natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by decide : 0 < 6) a)).trans_eq
    natDegree_X_pow_sub_C
  have heq : g.natDegree = 6 := hle.antisymm (Nat.le_of_dvd hpos hd)
  exact (associated_of_dvd_of_natDegree_le hdvd
    (X_pow_sub_C_ne_zero (by decide : 0 < 6) a) (heq.trans natDegree_X_pow_sub_C.symm).ge).irreducible hg

/-- First straighten the linear variable. Substituting Y=1 then rules out
every nonconstant factor of the monic polynomial in X. -/
theorem straight_irreducible (a b : ℕ) (hb : b.Coprime 6) :
    Irreducible ((X : (ℚ[X])[X]) ^ 6 - C (-(C (6:ℚ)^b * X^a))) := by
  apply Monic.irreducible_of_irreducible_map (φ := evalRingHom (1:ℚ)) _
    (monic_X_pow_sub_C _ (by decide : 6 ≠ 0))
  simpa using binomial_irreducible b hb

/-- In the nested polynomial ring, the inner X is the independent Y
and the outer X is the arithmetic-progression parameter. -/
theorem affine_irreducible (a b : ℕ) (ha : 0 < a) (hb : b.Coprime 6) :
    Irreducible ((C (C (a:ℚ)) * (X : (ℚ[X])[X]) + C (C (b:ℚ))) ^ 6 +
      C (C (6:ℚ)^b * X^a)) := by
  have hunit : IsUnit (C (a:ℚ)) :=
    (isUnit_iff_ne_zero.mpr (show (a:ℚ) ≠ 0 by exact_mod_cast ha.ne')).map _
  let : Invertible (C (a:ℚ)) := hunit.invertible
  let e := algEquivCMulXAddC (C (a:ℚ)) (C (b:ℚ))
  have hi := (MulEquiv.irreducible_iff e).mpr (straight_irreducible a b hb)
  simpa [e, algEquivCMulXAddC_apply, ← comp_eq_aeval] using hi

/-- The natural inputs (0,0) and (0,1) have relatively prime values,
which also excludes a fixed prime divisor on all integer inputs. -/
theorem no_fixed_prime (a b : ℕ) (ha : 0 < a) (hb : b.Coprime 6)
    (p : ℕ) (hp : p.Prime) :
    ¬ ∀ x y : ℕ, p ∣ (a*x+b)^6 + 6^b * y^a := by
  intro h
  have hz : p ∣ b^6 := by simpa [zero_pow ha.ne'] using h 0 0
  have ho : p ∣ b^6 + 6^b := by simpa using h 0 1
  have hc : (b^6).Coprime (b^6 + 6^b) :=
    Nat.coprime_self_add_right.mpr ((hb.pow_left 6).pow_right b)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hz ho)

end LeylandPolynomial

#print axioms LeylandPolynomial.affine_irreducible
#print axioms LeylandPolynomial.no_fixed_prime
