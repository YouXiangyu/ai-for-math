import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rational square classes of values of x²−a y² over totally real number fields

The original nondegenerate statement follows from the split-prime input H1.
All subsequent steps, including simultaneous approximation at two p-adic
embeddings and positivity at every real place, are proved here in Lean.
The existence of the split prime used in H1 is a classical theorem whose
proof is given by reference in the accompanying mathematical argument.

Source: https://mathoverflow.net/questions/268719
Statement: Left to Solve, mo-268719, original formalization by @thomasfredrickson.
Proof: @YouXiangyu with Codex (GPT-6.2 Astra).
-/

namespace OMA.R_mo_268719_R1

open scoped Padic

/-- The exact target, with its nondegeneracy hypothesis. -/
def Target : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] (a : K),
      a ≠ 0 →
      (∀ (x y : K),
        let c := x ^ 2 - a * y ^ 2
        ((∀ σ : K →+* ℝ, 0 < σ c) ∨ (∀ σ : K →+* ℝ, σ c < 0)) →
        ∃ (r : ℚ) (k : K), c = (r : K) * k ^ 2) →
      Module.finrank ℚ K = 1

/-- Two different embeddings at the same odd prime, with a square at the
first place and a unit at the second. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (a : K), a ≠ 0 → 1 < Module.finrank ℚ K →
    ∃ p : ℕ, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      2 < p ∧ ∃ σ τ : K →ₐ[ℚ] ℚ_[p], σ ≠ τ ∧
        (∃ z : ℚ_[p], z^2 = σ a) ∧ (τ a).valuation = 0

/-- Every nonempty local open set can be reached together with the stated
simultaneous archimedean lower bounds. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    (σ τ : K →ₐ[ℚ] ℚ_[p]), σ ≠ τ → ∀ (a : K) (U : Set (ℚ_[p] × ℚ_[p])),
    IsOpen U → U.Nonempty → ∃ x : K, (σ x,τ x) ∈ U ∧ ∀ e : K →+* ℝ, e a < (e x)^2

section

private theorem near_valuation {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (hy : y ≠ 0) (h : ‖x-y‖ < ‖y‖) : x ≠ 0 ∧ x.valuation = y.valuation := by
  have he : ‖x‖ = ‖y‖ := by
    have ht := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
    simpa only [sub_add_cancel,max_eq_right h.le] using ht
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,norm_zero] at he
    exact hy (norm_eq_zero.mp he.symm)
  refine ⟨hx,?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy] at he
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (p:ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  have hz := (zpow_right_inj₀ hp0 hp1).mp he
  omega

theorem main : H1 → H2 → Target := by
  intro hsplit happ K _ _ _ a ha hall
  by_contra hdeg
  have hbig : 1 < Module.finrank ℚ K := by have := Module.finrank_pos (R:=ℚ) (M:=K); omega
  obtain ⟨p,hp,hloc⟩ := hsplit K a ha hbig
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2,σ,τ,hστ,⟨z,hz⟩,hunit⟩ := hloc
  have hza : σ a ≠ 0 := (map_ne_zero σ).mpr ha
  have hta : τ a ≠ 0 := (map_ne_zero τ).mpr ha
  have hnz : z ≠ 0 := by intro h; simp [h] at hz; exact hza hz.symm
  let t := z*(1+(p:ℚ_[p]))
  let L := t^2-σ a
  let R := -τ a
  have hpz : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpu : ((p+2:ℕ):ℚ_[p]) ≠ 0 := by exact_mod_cast (show p+2 ≠0 by omega)
  have hL : L = z^2*(p:ℚ_[p])*((p+2:ℕ):ℚ_[p]) := by
    dsimp [L,t];rw [←hz]; push_cast; ring
  have hLn : L ≠ 0 := by rw [hL]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnz) hpz) hpu
  have hRn : R ≠ 0 := neg_ne_zero.mpr hta
  have hmod : ¬p ∣ p+2 := by
    intro hd
    have h2 : p ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
    exact (Nat.le_of_dvd (by decide : 0<2) h2).not_gt hp2
  have hLval : L.valuation = 2*z.valuation+1 := by
    rw [hL,Padic.valuation_mul (mul_ne_zero (pow_ne_zero _ hnz) hpz) hpu,
      Padic.valuation_mul (pow_ne_zero _ hnz) hpz,Padic.valuation_pow,
      Padic.valuation_p,Padic.valuation_natCast,padicValNat.eq_zero_of_not_dvd hmod]
    simp
  have hRval : R.valuation = 0 := by
    have he := Padic.valuation_pow (-1 : ℚ_[p]) 2
    norm_num at he
    dsimp [R]
    rw [show -τ a = (-1)*(τ a) by ring,Padic.valuation_mul (by norm_num) hta,hunit]
    omega
  let U : Set (ℚ_[p] × ℚ_[p]) :=
    {u | ‖(u.1^2-σ a)-L‖ < ‖L‖ ∧ ‖(u.2^2-τ a)-R‖ < ‖R‖}
  have hopen : IsOpen U := by
    have h₁ := isOpen_lt (f := fun u : ℚ_[p] × ℚ_[p] => ‖(u.1^2-σ a)-L‖)
      (g := fun _ => ‖L‖) (by fun_prop) continuous_const
    have h₂ := isOpen_lt (f := fun u : ℚ_[p] × ℚ_[p] => ‖(u.2^2-τ a)-R‖)
      (g := fun _ => ‖R‖) (by fun_prop) continuous_const
    exact h₁.inter h₂
  have hnon : U.Nonempty := by
    refine ⟨(t,0),?_⟩
    change ‖(t^2-σ a)-L‖ < ‖L‖ ∧ ‖((0:ℚ_[p])^2-τ a)-R‖ < ‖R‖
    simp [L,R,hLn,hta,t]
  obtain ⟨x,hx,hpos⟩ := happ p K σ τ hστ a U hopen hnon
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hA,hvA⟩ := near_valuation hLn hx1
  obtain ⟨hB,hvB⟩ := near_valuation hRn hx2
  obtain ⟨r,k,hrep⟩ := hall x 1 (Or.inl (by
    intro e
    simpa only [one_pow,mul_one,map_sub,map_pow,sub_pos] using hpos e))
  rw [one_pow,mul_one] at hrep
  have hs := congrArg σ hrep
  have ht' := congrArg τ hrep
  simp only [map_sub,map_pow,map_mul,map_ratCast] at hs ht'
  have hr : (r:ℚ_[p]) ≠ 0 := by intro e;rw [e,zero_mul] at hs; exact hA hs
  have hks : σ k ≠ 0 := by intro e;rw [e,zero_pow (by decide),mul_zero] at hs; exact hA hs
  have hkt : τ k ≠ 0 := by intro e;rw [e,zero_pow (by decide),mul_zero] at ht'; exact hB ht'
  rw [hs,Padic.valuation_mul hr (pow_ne_zero _ hks),Padic.valuation_pow,hLval] at hvA
  rw [ht',Padic.valuation_mul hr (pow_ne_zero _ hkt),Padic.valuation_pow,hRval] at hvB
  omega

end

end OMA.R_mo_268719_R1

open Filter Topology
open scoped Padic

private theorem pair_dense {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (σ τ : K →ₐ[ℚ] ℚ_[p]) (hne : σ ≠ τ) :
    DenseRange (fun x : K => (σ x, τ x)) := by
  classical
  obtain ⟨z,hz⟩ : ∃ z : K, σ z ≠ τ z := by
    by_contra! h
    exact hne (AlgHom.ext h)
  let f (w : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] :=
    (w.1 + w.2*σ z, w.1 + w.2*τ z)
  have hden : τ z-σ z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hf : Function.Surjective f := by
    rintro ⟨u,v⟩
    let s := (v-u)/(τ z-σ z)
    refine ⟨(u-s*σ z,s),?_⟩
    apply Prod.ext
    · dsimp [f]; ring
    · dsimp [f,s]; field_simp; ring
  let g : ℚ × ℚ → ℚ_[p] × ℚ_[p] := Prod.map ((↑) : ℚ → ℚ_[p]) ((↑) : ℚ → ℚ_[p])
  have hg : DenseRange g := (Padic.denseRange_ratCast p).prodMap (Padic.denseRange_ratCast p)
  have hh : DenseRange (f ∘ g) := hf.denseRange.comp hg (by dsimp [f]; fun_prop)
  refine Dense.mono ?_ hh
  rintro _ ⟨⟨r,s⟩,rfl⟩
  refine ⟨(r:K)+(s:K)*z,?_⟩
  simp [f,g]

theorem OMA.solution : OMA.R_mo_268719_R1.H2 := by
  intro p hp K _ _ σ τ hne a U hopen hnon
  obtain ⟨b,hb⟩ := (pair_dense σ τ hne).exists_mem_open hopen hnon
  have hpReal : Tendsto (fun n : ℕ => (p:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)
  have hp₀ : Tendsto (fun n : ℕ => (p:ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have hσ : Tendsto (fun n : ℕ => σ (b+(p:K)^n)) atTop (𝓝 (σ b)) := by
    simpa only [map_add,map_pow,map_natCast,add_zero] using
      (tendsto_const_nhds (x := σ b)).add hp₀
  have hτ : Tendsto (fun n : ℕ => τ (b+(p:K)^n)) atTop (𝓝 (τ b)) := by
    simpa only [map_add,map_pow,map_natCast,add_zero] using
      (tendsto_const_nhds (x := τ b)).add hp₀
  have hfin : ∀ᶠ n : ℕ in atTop, (σ (b+(p:K)^n),τ (b+(p:K)^n)) ∈ U :=
    (hσ.prodMk_nhds hτ) (hopen.mem_nhds hb)
  have hinf : ∀ᶠ n : ℕ in atTop, ∀ e : K →+* ℝ, e a < (e (b+(p:K)^n))^2 := by
    apply eventually_all.mpr
    intro e
    have ht := tendsto_atTop_add_const_left atTop (e b) hpReal
    filter_upwards [ht.eventually_gt_atTop (|e a|+1)] with n hn
    simp only [map_add,map_pow,map_natCast]
    have hlarge : 1 < e b+(p:ℝ)^n := by
      have := abs_nonneg (e a)
      linarith
    have hsq : e b+(p:ℝ)^n ≤ (e b+(p:ℝ)^n)^2 := by nlinarith
    exact (le_abs_self (e a)).trans_lt (lt_of_lt_of_le (by linarith) hsq)
  obtain ⟨n,hU,hpos⟩ := (hfin.and hinf).exists
  exact ⟨b+(p:K)^n,hU,hpos⟩


namespace QuadraticFormSquareClasses

theorem nondegenerate_form_of_split_primes (h : OMA.R_mo_268719_R1.H1) :
    OMA.R_mo_268719_R1.Target :=
  OMA.R_mo_268719_R1.main h OMA.solution

end QuadraticFormSquareClasses

#print axioms OMA.solution
#print axioms QuadraticFormSquareClasses.nondegenerate_form_of_split_primes
