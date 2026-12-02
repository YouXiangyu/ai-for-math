import RootIndex
import Mathlib.GroupTheory.Perm.Fin
namespace A006415.Audit
open Equiv
variable {n N : ℕ}

def BluePlanar (a : Perm (Dart n)) (T : Finset (Dart n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ Alternates x.val (a x).val y.val (a y).val

theorem alternates_swap_left {p q u v : ℕ} (h : Alternates p q u v) :
    Alternates q p u v := by
  have flip (z : ℕ) : Between q p z ↔ Between p q z := or_comm
  refine ⟨(flip u).trans (h.1.trans (not_congr (flip v)).symm),?_,?_⟩
  · exact fun hq hp => h.2.mp hp hq
  · exact fun np => Classical.byContradiction (fun nq => np (h.2.mpr nq))

private theorem val_distinct {x y : Dart n} (h : x ≠ y) : x.val ≠ y.val :=
  fun eq => h (Fin.ext eq)

private def sector (x x' z : Point N) : Prop := x.val < z.val ∧ z.val ≤ x'.val

private theorem sector_boundary (x y : Point N) (lt : x < y) :
    ¬ sector x y x ∧ sector x y y ∧ sector x y (finRotate _ x) ∧
    ¬ sector x y (finRotate _ y) ∧ ∀ z, z≠x → z≠y →
    (sector x y (finRotate _ z) ↔ sector x y z) := by
  have xy : x.val < y.val := lt
  have ne : x≠Fin.last N := by intro e; have := congrArg Fin.val e; simp at this; omega
  unfold sector
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [coe_finRotate_of_ne_last ne]; omega
  · rw [coe_finRotate]; split <;> omega
  · intro z hn hm
    have n1 : z.val ≠ x.val := fun e => hn (Fin.ext e)
    have n2 : z.val ≠ y.val := fun e => hm (Fin.ext e)
    rw [coe_finRotate]; split
    · rename_i e; have := congrArg Fin.val e; simp at this; omega
    · omega

private theorem stable_other {a : Perm (Dart n)} {T : Finset (Dart n)}
    (ai : ∀ z, a (a z)=z) (plan : BluePlanar a T) {x z : Dart n}
    (xt : x∈T) (zt : z∈T) (lt : x<a x) (ne : z≠x) (na : z≠a x) :
    sector (N:=2*(n+2)+1) x (a x) z ↔ sector x (a x) (a z) := by
  have nc := plan x xt z zt
  have azne : a z ≠ x := by intro eq; exact na (by simpa [ai] using congrArg a eq)
  have azna : a z ≠ a x := fun e => ne (a.injective e)
  have h1 := val_distinct ne
  have h2 := val_distinct na
  have h3 := val_distinct azne
  have h4 := val_distinct azna
  have hlt : x.val < (a x).val := lt
  unfold sector Alternates Between at *
  omega

private theorem sector_rotation {a b : Perm (Dart n)} {T : Finset (Dart n)}
    (ai : ∀ z, a (a z)=z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) (plan : BluePlanar a T)
    {x : Dart n} (xt : x∈T) (lt : x<a x) :
    Closed (finRotate (2*(n+3))*b) (sector (N:=2*(n+2)+1) x (a x)) := by
  obtain ⟨sx,sy,scx,scy,st⟩ := sector_boundary (N:=2*(n+2)+1) x (a x) lt
  intro z
  rw [Perm.mul_apply]
  by_cases eq : z=x
  · subst z; rw [hb,if_pos xt]; exact iff_of_false scy sx
  by_cases eq' : z=a x
  · subst z; rw [hb,if_pos ((pair x).1 xt),ai]; exact iff_of_true scx sy
  by_cases zt : z∈T
  · rw [hb,if_pos zt]
    have na : a z≠x := by intro e; exact eq' (by simpa [ai] using congrArg a e)
    exact (st (a z) na (fun h => eq (a.injective h))).trans
      (stable_other ai plan xt zt lt eq eq').symm
  · rw [hb,if_neg zt]; exact st z eq eq'

private theorem rep_orbit (r : Perm (Dart n)) (x : Dart n) :
    r.SameCycle x (represent r x).val := by
  classical
  have mem : x ∈ orbit r x := by simpa [orbit] using (Perm.SameCycle.rfl (f:=r) (x:=x))
  have m := (orbit r x).min'_mem ⟨x,mem⟩
  change r.SameCycle x ((orbit r x).min' ⟨x,mem⟩)
  simpa only [orbit,Finset.mem_filter,Finset.mem_univ,true_and] using m

private theorem follows {r : Perm (Dart n)} {S : Dart n → Prop} (hs : Closed r S)
    {x y : Dart n} (h : r.SameCycle x y) : S x ↔ S y := by
  obtain ⟨j,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',Perm.mul_apply,hs]; exact ih

theorem contour_tree_connected (a b : Perm (Dart n)) (T : Finset (Dart n))
    (ai : ∀ z, a (a z)=z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) :
    connected (finRotate (2*(n+3))*b) a T := by
  let c := finRotate (2*(n+3))
  let r := c*b
  have bi (z : Dart n) : b (b z)=z := by
    by_cases hz : z ∈ T
    · simp [hb,hz,(pair z).1 hz,ai]
    · simp [hb,hz]
  let step := fun x y : Dart n => r x = y ∨ x∈T ∧ a x=y
  have cb (x : Dart n) : Relation.ReflTransGen step x (c x) := by
    have toB : Relation.ReflTransGen step x (b x) := by
      by_cases hz : x∈T
      · rw [hb,if_pos hz]; exact .single (.inr ⟨hz,rfl⟩)
      · rw [hb,if_neg hz]
    exact toB.tail (.inl (by simp [r,Perm.mul_apply,bi]))
  intro x y
  have rotcycle : c.IsCycle := isCycle_finRotate_of_le (by omega)
  have rotfree (z : Dart n) : c z ≠ z := by
    have pos : 0 < 2*(n+2)+1 := by omega
    change finRotate ((2*(n+2)+1)+1) z ≠ z
    intro eq
    have hv := congrArg Fin.val eq
    rw [coe_finRotate] at hv
    split at hv
    · rename_i e; subst z; simp at hv
    · omega
  obtain ⟨j,rfl⟩ := (rotcycle.sameCycle (rotfree x) (rotfree y)).exists_nat_pow_eq
  change Relation.ReflTransGen step x ((c^j) x)
  induction j with
  | zero => exact .refl
  | succ j ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (cb _)

theorem planar_blue_vertex_count (a b : Perm (Dart n)) (T : Finset (Dart n))
    (ai : ∀ z, a (a z)=z) (free : ∀z, a z≠z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) (plan : BluePlanar a T) :
    cycles (finRotate (2*(n+3))*b) = (smallEnds a T).card+1 := by
  classical
  let r := finRotate (2*(n+3))*b
  let E := ↥(smallEnds a T)
  let f : Option E → ↥(vertices r) := fun t => match t with
    | none => represent r 0
    | some e => represent r (a e.val)
  have pick (e : E) (z : Dart n) (large : (a e.val).val < z.val ∨ z.val=0) :
      represent r (a e.val) ≠ represent r z := by
    obtain ⟨xt,lt⟩ := Finset.mem_filter.mp e.property
    have hr := sector_rotation ai pair hb plan xt lt
    intro eq
    have cy : r.SameCycle (a e.val) z :=
      (rep_orbit r (a e.val)).trans (by rw [eq]; exact (rep_orbit r z).symm)
    have hz := (follows hr cy).1 ⟨lt,le_rfl⟩
    unfold sector at hz
    omega
  have inj : Function.Injective f := by
    intro p q eq
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some e => exact ((pick e 0 (.inr rfl)) eq.symm).elim
    | some e =>
      cases q with
      | none => exact ((pick e 0 (.inr rfl)) eq).elim
      | some d =>
        rcases lt_trichotomy (a e.val).val (a d.val).val with lt | val | gt
        · exact (pick e (a d.val) (.inl lt) eq).elim
        · rw [show e=d from Subtype.ext (a.injective (Fin.ext val))]
        · exact (pick d (a e.val) (.inl gt) eq.symm).elim
  have bnd := Fintype.card_le_of_injective f inj
  have lo : (smallEnds a T).card + 1 ≤ cycles r := by
    change Fintype.card (Option ↥(smallEnds a T)) ≤ Fintype.card ↥(vertices r) at bnd
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at bnd
    exact bnd
  exact le_antisymm (edge_lower_bound r a T ai free pair (contour_tree_connected a b T ai pair hb)) lo

/-- A genuinely spanning labelled tree supplies an oriented Boolean cut for
each of its edges. All other blue edges preserve that cut. -/
theorem tree_edge_side (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z)=z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z∈T ↔ a z∈T) (sz : T.card=2*n) (v : cycles r=n+1)
    (conn : connected r a T) {x : Dart n} (xt : x∈T) :
    ∃ S : Dart n → Prop, ¬S x ∧ S (a x) ∧ Closed r S ∧
      ∀ z ∈ T, z ≠ x → z ≠ a x → (S (a z) ↔ S z) := by
  classical
  let U := (T.erase x).erase (a x)
  have dis : ¬connected r a U := erase_tree_edge_disconnected r a T inv free pair sz v xt
  unfold connected at dis
  push Not at dis
  obtain ⟨w,t,fail⟩ := dis
  let S := fun z => Relation.ReflTransGen
    (fun u v : Dart n => r u = v ∨ (u ∈ U ∧ a u = v)) w z
  have hr : Closed r S := perm_closed r S (fun z h => h.tail (.inl rfl))
  have rest (z : Dart n) (zt : z∈T) (zx : z≠x) (za : z≠a x) : S (a z) ↔ S z := by
    have zz : z∈U := by simp [U,zt,zx,za]
    have na : a z≠x := fun eq => za (by simpa [inv] using congrArg a eq)
    have nt : a z≠a x := fun eq => zx (a.injective eq)
    have az : a z∈U := by simp [U,(pair z).1 zt,na,nt]
    exact ⟨fun h => inv z ▸ h.tail (.inr ⟨az,rfl⟩), fun h => h.tail (.inr ⟨zz,rfl⟩)⟩
  have diff : ¬(S x ↔ S (a x)) := by
    intro eq
    have stable (z : Dart n) (zt : z∈T) : S (a z) ↔ S z := by
      by_cases zx : z=x
      · subst z; exact eq.symm
      by_cases za : z=a x
      · subst z; simpa [inv] using eq
      exact rest _ zt zx za
    apply fail
    have path := conn w t
    change S t
    clear fail
    induction path with
    | refl => exact .refl
    | tail _ h ih =>
      rcases h with e | ⟨hz,e⟩
      · exact e ▸ (hr _).2 ih
      · exact e ▸ (stable _ hz).2 ih
  by_cases sx : S x
  · have na : ¬ S (a x) := fun h => diff (iff_of_true sx h)
    exact ⟨fun z => ¬S z,fun h => h sx,na,fun z => not_congr (hr z),
      fun z zt zx za => not_congr (rest z zt zx za)⟩
  · have sa : S (a x) := by by_contra h; exact diff (iff_of_false sx h)
    exact ⟨S,sx,sa,hr,rest⟩

/-- In any indexing reading the genuine tree contour in order, all of its
blue chords are noninterleaving, including at a shared vertex of the map. -/
theorem tree_blue_noncrossing (r a b : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z)=z) (free : ∀ z, a z ≠ z) (pair : ∀ z, z∈T ↔ a z∈T)
    (sz : T.card=2*n) (v : cycles r=n+1) (conn : connected r a T)
    (hb : ∀ z, b z = if z∈T then a z else z) (e : Perm (Dart n))
    (idx : ∀ z, e ((r*b) z) = finRotate _ (e z)) :
    ∀ x ∈ T, ∀ y ∈ T, ¬ Alternates (e x).val (e (a x)).val (e y).val (e (a y)).val := by
  classical
  let c := r*b
  have full := tree_contour_full_cycle r a b T inv free pair sz v conn hb
  have asc (x : Dart n) (xt : x∈T) (lt : e x < e (a x)) (y : Dart n) (yt : y∈T) :
      ¬ Alternates (e x).val (e (a x)).val (e y).val (e (a y)).val := by
    obtain ⟨S,sx,sa,hr,rest⟩ := tree_edge_side r a T inv free pair sz v conn xt
    let J := fun z => sector (N:=2*(n+2)+1) (e x) (e (a x)) (e z)
    obtain ⟨jx,ja,jcx,jca,jrest⟩ := sector_boundary (N:=2*(n+2)+1) (e x) (e (a x)) lt
    let M := fun z => (S z ↔ J z)
    have cm : Closed c M := by
      intro z
      by_cases zx : z=x
      · subst z
        have sc : S (c x) := by simpa [c,Perm.mul_apply,hb,xt] using (hr (a x)).2 sa
        have jc : J (c x) := by change sector _ _ (e ((r*b) x)); rw [idx]; exact jcx
        exact iff_of_true (iff_of_true sc jc) (iff_of_false sx jx)
      by_cases za : z=a x
      · subst z
        have sc : ¬S (c (a x)) := by
          simpa [c,Perm.mul_apply,hb,(pair x).1 xt,inv] using (fun h => sx ((hr x).1 h))
        have jc : ¬ J (c (a x)) := by
          change ¬ sector _ _ (e ((r*b) (a x))); rw [idx]; exact jca
        exact iff_of_true (iff_of_false sc jc) (iff_of_true sa ja)
      have sc : S (c z) ↔ S z := by
        by_cases zt : z∈T
        · simpa [c,Perm.mul_apply,hb,zt] using (hr (a z)).trans (rest z zt zx za)
        · simpa [c,Perm.mul_apply,hb,zt] using hr z
      have jc : J (c z) ↔ J z := by
        change sector _ _ (e ((r*b) z)) ↔ _
        rw [idx]
        exact jrest _ (fun eq => zx (e.injective eq)) (fun eq => za (e.injective eq))
      exact iff_congr sc jc
    have eq (z : Dart n) : S z ↔ J z := (follows cm (full x z)).1 (iff_of_false sx jx)
    by_cases yx : y=x
    · subst y; simp [Alternates,Between]
    by_cases ya : y=a x
    · subst y; simp [Alternates,Between,inv]
    have st := ((eq y).symm.trans (rest y yt yx ya).symm).trans (eq (a y))
    have ne (i j : Dart n) (h : i≠j) : (e i).val ≠ (e j).val := val_distinct (fun q => h (e.injective q))
    have h1 := ne y x yx
    have h2 := ne y (a x) ya
    have h3 := ne (a y) x (fun q => ya (by simpa [inv] using congrArg a q))
    have h4 := ne (a y) (a x) (fun q => yx (a.injective q))
    have hlt : (e x).val < (e (a x)).val := lt
    unfold J sector at st
    unfold Alternates Between
    omega
  intro x xt y yt
  rcases lt_trichotomy (e x) (e (a x)) with lt | eq | gt
  · exact asc x xt lt y yt
  · exact (free x (e.injective eq).symm).elim
  · have swap := asc (a x) ((pair x).1 xt) (by simpa [inv] using gt) y yt
    rw [inv] at swap
    exact fun h => swap (alternates_swap_left h)

theorem valid_blue_planar (d : MapData n) (v : d.Valid) (e : Perm (Dart n))
    (idx : ∀ z, e ((d.rotation * partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1) z)
      = finRotate _ (e z)) :
    BluePlanar (e.permCongr d.partner) (d.tree.image e) := by
  have h := tree_blue_noncrossing d.rotation d.partner _ d.tree
    (fun z => congrArg (fun (p : Perm (Dart n)) => p z) v.1) v.2.1
    v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.1 v.2.2.1 v.2.2.2.2.2.2.2.2
    (fun z => rfl) e idx
  intro u um w wm
  obtain ⟨x,xt,rfl⟩ := Finset.mem_image.mp um
  obtain ⟨y,yt,rfl⟩ := Finset.mem_image.mp wm
  simpa using h x xt y yt

#print axioms valid_blue_planar
#print axioms planar_blue_vertex_count
end A006415.Audit
