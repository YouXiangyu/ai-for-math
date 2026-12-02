import TreeContour

namespace A006415.Audit
open Equiv
variable {N n : ℕ}

theorem root_index_of_full {c : Perm (Point N)} (pos : 0 < N)
    (full : ∀ x y, c.SameCycle x y) :
    ∃! e : Perm (Point N), e 0 = 0 ∧ ∀ z, e (c z) = finRotate _ (e z) := by
  classical
  have nonfixed (z : Point N) : c z ≠ z := by
    intro fix
    have allz (y : Point N) : z=y := (full z y).eq_of_left fix
    have eq : (0 : Point N) = Fin.last N := (allz 0).symm.trans (allz _)
    have := congrArg Fin.val eq
    simp at this
    omega
  have cyc : c.IsCycle := ⟨0,nonfixed _,fun y _ => full 0 y⟩
  have order : orderOf c = N+1 := by
    have supports : c.support = Finset.univ := by ext z; simp [Perm.mem_support,nonfixed z]
    rw [cyc.orderOf,supports,Finset.card_univ,Fintype.card_fin]
  let f : Point N → Point N := fun z => (c^z.val) 0
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨k,hk,eq⟩ := (full 0 y).exists_pow_eq'
    exact ⟨⟨k,order ▸ hk⟩,eq⟩
  let p : Perm (Point N) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  have formula (z : Point N) : p z = (c^z.val) 0 := rfl
  have root : p 0 = 0 := by rw [formula]; rfl
  have succ (z : Point N) : p (finRotate _ z) = c (p z) := by
    rw [formula,formula,coe_finRotate]
    split
    · rename_i eq
      subst z
      have h := congrArg (fun (g : Perm (Point N)) => g 0) (pow_orderOf_eq_one c)
      rw [order,pow_succ',Perm.mul_apply] at h
      simpa using h.symm
    · simp [pow_succ',Perm.mul_apply]
  have ep (z : Point N) : p.symm (c z) = finRotate _ (p.symm z) := by
    apply p.injective
    simpa using (succ (p.symm z)).symm
  refine ⟨p.symm,⟨p.symm_apply_eq.mpr root.symm,ep⟩,?_⟩
  rintro t ⟨t0,ht⟩
  apply Equiv.ext
  intro z
  obtain ⟨k,rfl⟩ := (full 0 z).exists_nat_pow_eq
  induction k with
  | zero => simpa using t0.trans ((p.symm_apply_eq.mpr root.symm).symm)
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ht,ep,ih]

/-- The unique root-preserving cyclic coordinates required by the canonical
diagram and the red-root enumeration. The data are the actual MapData.Valid
hypotheses, and the permutation acts on the project's own dart type. -/
theorem valid_root_index (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∃! e : Perm (Dart n), e 0 = 0 ∧
      ∀ z, e ((d.rotation*b) z) = finRotate (2*(n+3)) (e z) := by
  exact root_index_of_full (N:=2*(n+2)+1) (by omega) (valid_full_cycle d v)

theorem valid_chord_connected (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∃ e : Perm (Dart n), e 0 = 0 ∧
      (∀ z, e ((d.rotation*b) z) = finRotate _ (e z)) ∧
      ChordConnected (N:=2*(n+2)+1) (e.permCongr d.partner) := by
  let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
  obtain ⟨e,⟨root,es⟩,_⟩ := valid_root_index d v
  refine ⟨e,root,es,?_⟩
  have hb (z : Dart n) : b z = if z ∈ d.tree then d.partner z else z := rfl
  have invol (z : Dart n) : d.partner (d.partner z) = z :=
    congrArg (fun (p : Perm (Dart n)) => p z) v.1
  have bi (z : Dart n) : b (b z) = z := by
    by_cases hz : z ∈ d.tree
    · simp [hb,hz,(v.2.2.2.2.2.2.1 z).1 hz,invol]
    · simp [hb,hz]
  have col (z : Dart n) : b z = z ∨ b z = d.partner z := by
    by_cases hz : z ∈ d.tree <;> simp [hb,hz]
  apply (splitSafe_iff_chordConnected d.rotation d.partner b e (e.permCongr d.partner)
    (fun z => by simp) es v.2.2.2.2.1 bi col).1
  exact v.2.2.2.2.2.1

#print axioms valid_root_index
#print axioms valid_chord_connected
end A006415.Audit
