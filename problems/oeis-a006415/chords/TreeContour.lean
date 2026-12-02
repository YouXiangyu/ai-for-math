import TreeBound

namespace A006415.Audit
open Equiv
variable {n : ℕ}

private theorem disconnect_cut (r a : Perm (Dart n)) (U : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (pair : ∀ z, z ∈ U ↔ a z ∈ U)
    (dis : ¬connected r a U) :
    ∃ S : Dart n → Prop, (∃ w, S w) ∧ (∃ w, ¬S w) ∧ Closed r S ∧
      ∀ z ∈ U, (S (a z) ↔ S z) := by
  classical
  unfold connected at dis
  push Not at dis
  obtain ⟨x,y,hxy⟩ := dis
  let S := fun z => Relation.ReflTransGen
    (fun u v : Dart n => r u = v ∨ (u ∈ U ∧ a u = v)) x z
  have step (z : Dart n) (hz : z ∈ U) (hs : S z) : S (a z) := hs.tail (.inr ⟨hz,rfl⟩)
  exact ⟨S,⟨x,.refl⟩,⟨y,hxy⟩,perm_closed r S (fun _ h => h.tail (.inl rfl)),
    fun z hz => ⟨fun hs => inv z ▸ step (a z) ((pair z).1 hz) hs,step z hz⟩⟩

private theorem no_cut_connected (r a : Perm (Dart n)) (T : Finset (Dart n))
    (conn : connected r a T) (S : Dart n → Prop) (hr : Closed r S)
    (htr : ∀ z ∈ T, S (a z) ↔ S z) (x y : Dart n) (hx : S x) : S y := by
  have path := conn x y
  induction path with
  | refl => exact hx
  | tail _ h ih =>
    rcases h with e | ⟨hz,e⟩
    · exact e ▸ (hr _).2 ih
    · exact e ▸ (htr _ hz).2 ih

/-- Every edge in a connected n-edge set on n+1 original rotation cycles is
a bridge, computed on the original labelled darts. -/
theorem erase_tree_edge_disconnected (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (sz : T.card = 2*n) (vertices : cycles r = n+1)
    {x : Dart n} (hx : x ∈ T) :
    ¬connected r a ((T.erase x).erase (a x)) := by
  classical
  let U := (T.erase x).erase (a x)
  have mem (z : Dart n) : z ∈ U ↔ z ≠ a x ∧ z ≠ x ∧ z ∈ T := by simp [U]
  have pairU (z : Dart n) : z ∈ U ↔ a z ∈ U := by
    have azx : a z = x ↔ z = a x := by
      constructor
      · intro h; simpa [inv] using congrArg a h
      · rintro rfl; exact inv _
    simp only [mem,ne_eq,a.injective.eq_iff,azx,pair z]
    tauto
  have sz1 := Finset.card_erase_add_one hx
  have ax : a x ∈ T.erase x := Finset.mem_erase.mpr ⟨free x,(pair x).1 hx⟩
  have sz2 := Finset.card_erase_add_one ax
  have sU : U.card+2=T.card := by unfold U; omega
  intro conn
  have up := edge_lower_bound r a U inv free pairU conn
  have dn := twice_smallEnds a U inv free pairU
  omega

theorem tree_contour_full_cycle (r a b : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (sz : T.card = 2*n) (vertices : cycles r = n+1)
    (conn : connected r a T) (hb : ∀ z, b z = if z ∈ T then a z else z) :
    ∀ x y, (r*b).SameCycle x y := by
  classical
  let c := r*b
  have bi (z : Dart n) : b (b z) = z := by
    by_cases hz : z ∈ T
    · simp [hb,hz,(pair z).1 hz,inv]
    · simp [hb,hz]
  have edge (x : Dart n) (hx : x ∈ T) : c.SameCycle x (a x) := by
    let U := (T.erase x).erase (a x)
    have mem (z : Dart n) : z ∈ U ↔ z ≠ a x ∧ z ≠ x ∧ z ∈ T := by simp [U]
    have axiff (z : Dart n) : a z = x ↔ z = a x := by
      constructor
      · intro h; simpa [inv] using congrArg a h
      · rintro rfl; exact inv _
    have pairU (z : Dart n) : z ∈ U ↔ a z ∈ U := by
      simp only [mem,ne_eq,a.injective.eq_iff,axiff,pair z]
      tauto
    have dc := erase_tree_edge_disconnected r a T inv free pair sz vertices hx
    obtain ⟨S,⟨w,hw⟩,⟨t,ht⟩,hr,hU⟩ := disconnect_cut r a U inv pairU dc
    have diff : ¬(S x ↔ S (a x)) := by
      intro eq
      apply ht
      apply no_cut_connected r a T conn S hr _ w t hw
      intro z hz
      by_cases ex : z=x
      · subst z; exact eq.symm
      by_cases ex' : z=a x
      · subst z; simpa [inv] using eq
      exact hU z ((mem z).2 ⟨ex',ex,hz⟩)
    have entry : S (c x) ↔ S (a x) := by simpa [c,Perm.mul_apply,hb,hx] using hr (a x)
    have exit_ : S (c (a x)) ↔ S x := by
      simpa [c,Perm.mul_apply,hb,(pair x).1 hx,inv] using hr x
    have rest (z : Dart n) (zx : z ≠ x) (za : z ≠ a x) : S (c z) ↔ S z := by
      by_cases hz : z ∈ T
      · have hzz := (hr (a z)).trans (hU z ((mem z).2 ⟨za,zx,hz⟩))
        simpa [c,Perm.mul_apply,hb,hz] using hzz
      · simpa [c,Perm.mul_apply,hb,hz] using hr z
    by_cases sx : S x
    · have sa : ¬S (a x) := fun h => diff (iff_of_true sx h)
      exact (sameCycle_of_arc c S (a x) x sa sx (exit_.2 sx)
        (fun z za zx => rest z zx za)).symm
    · have sa : S (a x) := by by_contra h; exact diff (iff_of_false sx h)
      exact sameCycle_of_arc c S x (a x) sx sa (entry.2 sa) rest
  have atb (z : Dart n) : c.SameCycle z (b z) := by
    by_cases hz : z ∈ T
    · simpa [hb,hz] using edge z hz
    · simpa [hb,hz] using (Perm.SameCycle.rfl (f:=c) (x:=z))
  have atr (z : Dart n) : c.SameCycle z (r z) := by
    have hh : c (b z) = r z := by simp [c,Perm.mul_apply,bi]
    rw [← hh]
    exact (atb z).apply_right
  intro x y
  have path := conn x y
  change c.SameCycle x y
  induction path with
  | refl => exact .rfl
  | tail _ h ih =>
    rcases h with e | ⟨hz,e⟩
    · exact e ▸ ih.trans (atr _)
    · exact e ▸ ih.trans (edge _ hz)

theorem valid_full_cycle {n : ℕ} (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∀ x y, (d.rotation*b).SameCycle x y := by
  obtain ⟨hi,hf,hv,_,_,_,hp,hs,hc⟩ := v
  apply tree_contour_full_cycle d.rotation d.partner _ d.tree
  · intro z; exact congrArg (fun (p : Perm (Dart n)) => p z) hi
  · exact hf
  · exact hp
  · exact hs
  · exact hv
  · exact hc
  · intro z; rfl

#print axioms valid_full_cycle
end A006415.Audit
