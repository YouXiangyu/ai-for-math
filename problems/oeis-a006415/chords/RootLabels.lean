import MapCount
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Tactic.Group

namespace A006415
namespace ChordProof

open Equiv Equiv.Perm

/-- A root-preserving map isomorphism is determined on all darts by its
action at the root. The connectedness is the predicate in the original problem. -/
theorem rooted_iso_unique {n : ℕ} {d : MapData n} (hd : d.Valid)
    (s t : Perm (Dart n)) (r' a' : Perm (Dart n)) (hroot : s 0 = t 0)
    (hsr : ∀ x, s (d.rotation x) = r' (s x)) (htr : ∀ x, t (d.rotation x) = r' (t x))
    (hsa : ∀ x, s (d.partner x) = a' (s x)) (hta : ∀ x, t (d.partner x) = a' (t x)) :
    s = t := by
  apply Equiv.ext
  intro x
  have h := hd.2.2.2.2.1 0 x
  induction h with
  | refl => exact hroot
  | tail _ step ih =>
    rcases step with h | ⟨_, h⟩
    · subst_vars
      exact (hsr _).trans ((congrArg r' ih).trans (htr _).symm)
    · subst_vars
      exact (hsa _).trans ((congrArg a' ih).trans (hta _).symm)

private noncomputable def rep {n : ℕ} (r : Perm (Dart n)) (x : Dart n) : Dart n := by
  classical
  exact (Finset.univ.filter (r.SameCycle x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl r x⟩⟩

private theorem rep_cycle {n : ℕ} (r : Perm (Dart n)) (x : Dart n) :
    r.SameCycle x (rep r x) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem rep_le {n : ℕ} (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    rep r x ≤ y := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem rep_eq_of_sameCycle {n : ℕ} {r : Perm (Dart n)} {x y : Dart n}
    (h : r.SameCycle x y) : rep r x = rep r y :=
  le_antisymm (rep_le r (h.trans (rep_cycle r y))) (rep_le r (h.symm.trans (rep_cycle r x)))

private theorem rep_fixed_iff {n : ℕ} (r : Perm (Dart n)) (x : Dart n) :
    rep r x = x ↔ ∀ k : ℕ, x ≤ (r ^ k) x := by
  constructor
  · intro h k
    calc
      x = rep r x := h.symm
      _ ≤ (r ^ k) x := rep_le r ⟨(k : ℤ), by simp⟩
  · intro h
    refine le_antisymm (rep_le r (SameCycle.refl r x)) ?_
    obtain ⟨k, hk⟩ := (rep_cycle r x).exists_nat_pow_eq
    exact hk ▸ h k

/-- The min-based cycle count in the original definition is invariant under
arbitrary changes of dart labels, even though a change need not preserve order. -/
theorem cycles_conj {n : ℕ} (g r : Perm (Dart n)) :
    cycles (g * r * g⁻¹) = cycles r := by
  classical
  let r' := g * r * g⁻¹
  let F (p : Perm (Dart n)) := Finset.univ.filter fun x => ∀ k : ℕ, x ≤ (p ^ k) x
  have hav (p : Perm (Dart n)) (x : Dart n) : x ∈ F p ↔ rep p x = x := by
    simp [F, rep_fixed_iff]
  change (F r').card = (F r).card
  apply Finset.card_bij' (fun x _ => rep r (g⁻¹ x)) (fun y _ => rep r' (g y))
  · intro x _
    exact (hav _ _).2 (rep_eq_of_sameCycle (rep_cycle r _).symm)
  · intro y _
    exact (hav _ _).2 (rep_eq_of_sameCycle (rep_cycle r' _).symm)
  · intro x hx
    apply (rep_eq_of_sameCycle (y := x) ?_).trans ((hav _ _).1 hx)
    simpa [r'] using (rep_cycle r (g⁻¹ x)).symm.conj (g := g)
  · intro y hy
    apply (rep_eq_of_sameCycle (y := y) ?_).trans ((hav _ _).1 hy)
    have hc := (rep_cycle r' (g y)).symm
    simpa [r', sameCycle_conj] using hc

/-- Relabel all darts. -/
noncomputable def relabel {n : ℕ} (g : Perm (Dart n)) (d : MapData n) : MapData n where
  rotation := g * d.rotation * g⁻¹
  partner := g * d.partner * g⁻¹
  tree := d.tree.map g.toEmbedding

theorem connected_relabel {n : ℕ} {r a : Perm (Dart n)} {E : Finset (Dart n)}
    (g : Perm (Dart n)) (h : connected r a E) :
    connected (g*r*g⁻¹) (g*a*g⁻¹) (E.map g.toEmbedding) := by
  intro x y
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨y, rfl⟩ := g.surjective y
  refine Relation.ReflTransGen.lift (fun z => g z) ?_ x y (h x y)
  intro u v huv
  rcases huv with hr | ⟨he, ha⟩
  · left
    simp [mul_apply, hr]
  · right
    exact ⟨by simpa using he, by simp [mul_apply, ha]⟩

theorem valid_relabel {n : ℕ} {d : MapData n} (g : Perm (Dart n)) (h : d.Valid) :
    (relabel g d).Valid := by
  classical
  rcases h with ⟨hpair, hne, hv, hf, hconn, hsplit, htree, hsize, hspan⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  unfold relabel
  simp only
  refine ⟨?_, ?_, (cycles_conj _ _).trans hv, ?_, ?_, ?_, ?_, ?_, connected_relabel g hspan⟩
  · calc
      (g * d.partner * g⁻¹) * (g * d.partner * g⁻¹) = g * (d.partner * d.partner) * g⁻¹ := by group
      _ = 1 := by simp [hpair]
  · intro x hx
    obtain ⟨y, rfl⟩ := g.surjective x
    exact hne y (by simpa [mul_apply] using hx)
  · rw [show (g * d.rotation * g⁻¹) * (g * d.partner * g⁻¹) = g * (d.rotation * d.partner) * g⁻¹ by group]
    exact (cycles_conj _ _).trans hf
  · simpa using connected_relabel g hconn
  · intro x y hxy hp
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    have hxy' : x ≠ y := by simpa using hxy
    have hp' : ∃ k : ℕ, (d.rotation^k) x = y := by
      simpa [conj_pow, mul_apply] using hp
    have hc := connected_relabel g (hsplit x y hxy' hp')
    have hg : g * (d.rotation * Equiv.swap x y) * g⁻¹ =
        (g * d.rotation * g⁻¹) * Equiv.swap (g x) (g y) := by
      rw [show g * (d.rotation * Equiv.swap x y) * g⁻¹ =
        (g * d.rotation * g⁻¹) * ((g * Equiv.swap x y) * g⁻¹) by group]
      rw [mul_swap_eq_swap_mul]
      group
    simpa [hg] using hc
  · intro x
    obtain ⟨x, rfl⟩ := g.surjective x
    simpa [mul_apply] using htree x
  · simpa using hsize

abbrev RootGroup (n : ℕ) := MulAction.stabilizer (Perm (Dart n)) (0 : Dart n)
abbrev ValidMaps (n : ℕ) := {d : MapData n // d.Valid}

instance (n : ℕ) : Finite (MapData n) := Finite.of_injective
  (fun d : MapData n => (d.rotation, d.partner, d.tree)) (by
    intro d e h
    cases d
    cases e
    simpa using h)

noncomputable instance (n : ℕ) : MulAction (RootGroup n) (ValidMaps n) where
  smul g d := ⟨relabel g.val d.val, valid_relabel g.val d.property⟩
  one_smul d := by
    apply Subtype.ext
    change relabel 1 d.val = d.val
    cases d with
    | mk d hd => cases d; simp [relabel]; exact Finset.map_refl
  mul_smul g k d := by
    apply Subtype.ext
    change relabel (g.val*k.val) d.val = relabel g.val (relabel k.val d.val)
    cases d with
    | mk d hd => cases d; simp [relabel, mul_assoc, Finset.map_map]; rfl

abbrev RootedClasses (n : ℕ) := MulAction.orbitRel.Quotient (RootGroup n) (ValidMaps n)

theorem root_smul_free {n : ℕ} (g : RootGroup n) (d : ValidMaps n) (hg : g • d = d) : g = 1 := by
  apply Subtype.ext
  have h : relabel g.val d.val = d.val := congrArg Subtype.val hg
  apply rooted_iso_unique d.property g.val 1 d.val.rotation d.val.partner g.property
  · intro x
    have h' := congrArg (fun e : MapData n => e.rotation (g.val x)) h
    simpa [relabel, mul_apply] using h'
  · intro x; rfl
  · intro x
    have h' := congrArg (fun e : MapData n => e.partner (g.val x)) h
    simpa [relabel, mul_apply] using h'
  · intro x; rfl

theorem card_rootGroup (n : ℕ) :
    Nat.card (RootGroup n) = (2 * (n + 3) - 1).factorial := by
  classical
  let α := Dart n
  let _ : Fintype (RootGroup n) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (Perm α) (0 : α)) := Fintype.ofFinite _
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Perm α) (0 : α)
  have horb : Fintype.card (MulAction.orbit (Perm α) (0 : α)) = 2 * (n + 3) := by
    rw [Fintype.card_congr (Equiv.setCongr (MulAction.orbit_eq_univ (Perm α) (0 : α)))]
    simp [α, Dart]
  rw [horb, Fintype.card_perm] at h
  have hs : Fintype.card α = 2 * (n + 3) := by simp [α, Dart]
  rw [hs] at h
  have hp : 0 < 2 * (n + 3) := by omega
  have hf : (2*(n+3)).factorial = (2*(n+3)) * (2*(n+3)-1).factorial := by
    simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (2*(n+3)-1)
  rw [hf] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- The division in the original mapCount is precisely the number of orbits
of valid labelled triples under relabellings fixing the root dart. -/
theorem mapCount_eq_card_rootedClasses (n : ℕ) : mapCount n = Nat.card (RootedClasses n) := by
  classical
  let G := RootGroup n
  let V := ValidMaps n
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (RootedClasses n) := Fintype.ofFinite _
  let _ (v : V) : Fintype (MulAction.stabilizer G v) := Fintype.ofFinite _
  have hstab (v : V) : Fintype.card (MulAction.stabilizer G v) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun g => ?_⟩
    apply Subtype.ext
    exact root_smul_free g.val v g.property
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G V
  simp only [hstab, Nat.div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Nat.card V / _ = Nat.card (RootedClasses n)
  rw [← card_rootGroup, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (congrArg (fun k => k / Fintype.card G) h).trans (Nat.mul_div_cancel _ Fintype.card_pos)

abbrev RedLabelled (n : ℕ) := {d : ValidMaps n // (0 : Dart n) ∉ d.val.tree}

private theorem red_preserved {n : ℕ} (g : RootGroup n) {d : ValidMaps n}
    (h : (0 : Dart n) ∉ d.val.tree) : (0 : Dart n) ∉ (g • d).val.tree := by
  change (0 : Dart n) ∉ d.val.tree.map g.val.toEmbedding
  rw [← show g.val 0 = 0 from g.property]
  simpa using h

noncomputable instance (n : ℕ) : MulAction (RootGroup n) (RedLabelled n) where
  smul g d := ⟨g • d.val, red_preserved g d.property⟩
  one_smul d := Subtype.ext (one_smul (RootGroup n) d.val)
  mul_smul g h d := Subtype.ext (mul_smul g h d.val)

/-- Genuine maps with a root dart outside the distinguished spanning tree,
modulo every root-preserving relabelling. -/
abbrev RedRootedClasses (n : ℕ) := MulAction.orbitRel.Quotient (RootGroup n) (RedLabelled n)

private theorem free_card (G V : Type) [Group G] [Finite G] [Finite V] [MulAction G V]
    (free : ∀ (g : G) (v : V), g • v = v → g = 1) :
    Nat.card V = Nat.card (MulAction.orbitRel.Quotient G V) * Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  let _ (v : V) : Fintype (MulAction.stabilizer G v) := Fintype.ofFinite _
  have hstab (v : V) : Fintype.card (MulAction.stabilizer G v) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨1, fun g => Subtype.ext (free g.val v g.property)⟩
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G V
  simp only [hstab, Nat.div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

private noncomputable def swapRoot {n : ℕ} (x : Dart n) (d : ValidMaps n) : ValidMaps n :=
  ⟨relabel (Equiv.swap 0 x) d.val, valid_relabel _ d.property⟩

private theorem swapRoot_twice {n : ℕ} (x : Dart n) (d : ValidMaps n) :
    swapRoot x (swapRoot x d) = d := by
  apply Subtype.ext
  change relabel _ (relabel _ d.val) = d.val
  cases d with
  | mk d hd =>
    cases d
    simp [relabel, Finset.map_map, mul_assoc]
    ext z
    simp

private noncomputable def swapMark (n : ℕ) : (ValidMaps n × Dart n) ≃ (ValidMaps n × Dart n) where
  toFun v := (swapRoot v.2 v.1, v.2)
  invFun v := (swapRoot v.2 v.1, v.2)
  left_inv := fun v => Prod.ext (swapRoot_twice v.2 v.1) rfl
  right_inv := fun v => Prod.ext (swapRoot_twice v.2 v.1) rfl

private theorem red_dart_count {n : ℕ} (d : ValidMaps n) :
    Nat.card {x : Dart n // x ∉ d.val.tree} = 6 := by
  classical
  have hd : d.val.tree.card = 2*n := d.property.2.2.2.2.2.2.2.1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp [Dart, hd]
  omega

private theorem double_mark_labelled (n : ℕ) :
    Nat.card (ValidMaps n) * 6 = Nat.card (RedLabelled n) * (2*(n+3)) := by
  classical
  let V := ValidMaps n
  let H := Dart n
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (RedLabelled n) := Fintype.ofFinite _
  let P (d : V) (x : H) := x ∉ d.val.tree
  let Q (p : V × H) := (0 : H) ∉ p.1.val.tree
  let e : {p : V × H // P p.1 p.2} ≃ {p : V × H // Q p} :=
    (swapMark n).subtypeEquiv (fun p => by
      change p.2 ∉ p.1.val.tree ↔ 0 ∉ p.1.val.tree.map (Equiv.swap 0 p.2).toEmbedding
      rw [← show (Equiv.swap (0:H) p.2) p.2 = 0 from Equiv.swap_apply_right _ _]
      simp)
  let full : (Σ d : V, {x : H // P d x}) ≃ RedLabelled n × H :=
    ((Equiv.subtypeProdEquivSigmaSubtype P).symm.trans e).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := V) (β := H) (p := fun d => (0 : H) ∉ d.val.tree))
  have h := Fintype.card_congr full
  have hred (d : V) : Fintype.card {x : H // P d x} = 6 := by
    simpa only [Nat.card_eq_fintype_card] using red_dart_count d
  simp only [Fintype.card_sigma, Fintype.card_prod, hred, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h.trans (congrArg (Fintype.card (RedLabelled n) * ·) (Fintype.card_fin _))

/-- Restoring an arbitrary root from a red root, as an unconditional theorem
about the original mapCount and genuinely rooted map isomorphism classes. -/
theorem red_root_ratio (n : ℕ) :
    6 * mapCount n = (2*(n+3)) * Nat.card (RedRootedClasses n) := by
  have ha := free_card (RootGroup n) (ValidMaps n) root_smul_free
  have hr := free_card (RootGroup n) (RedLabelled n) (fun g d h =>
    root_smul_free g d.val (congrArg Subtype.val h))
  have h := double_mark_labelled n
  rw [ha, hr] at h
  rw [mapCount_eq_card_rootedClasses]
  have hg : 0 < Nat.card (RootGroup n) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    6 * Nat.card (RootedClasses n) * Nat.card (RootGroup n) =
        Nat.card (RootedClasses n) * Nat.card (RootGroup n) * 6 := by ac_rfl
    _ = Nat.card (RedRootedClasses n) * Nat.card (RootGroup n) * (2*(n+3)) := h
    _ = (2*(n+3)) * Nat.card (RedRootedClasses n) * Nat.card (RootGroup n) := by ac_rfl

end ChordProof
end A006415
