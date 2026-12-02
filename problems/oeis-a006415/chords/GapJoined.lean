import ChordProjection
import ThreeRed
import BlueSupport
import ProjectedCensus

namespace A006415.ChordProof
open Equiv A006415.Audit A006415.SixSlots
variable {n : ℕ}

private theorem packing : ∀ r : reds.toFinset,
    r.val.toFinset.card=3 ∧
    (∀ e : Edge, e∈r.val → e.1<e.2 ∧ pairMate r.val e.1 = e.2) ∧
    (∀ i : Slot, ∃ e : Edge, e∈r.val ∧ (e.1=i ∨ e.2=i)) := by decide

private abbrev RedNode (p : PositionedPairing n) := ↥(redList p).val.toFinset
private abbrev BlueNode (p : PositionedPairing n) := ↥(blueReps p)

private def dartPick (p : PositionedPairing n) : RedNode p ⊕ BlueNode p → Dart n :=
  Sum.elim (fun r => redPos p r.val.1) (fun b => b.val)

private theorem red_ordered (p : PositionedPairing n) (r : RedNode p) :
    r.val.1 < r.val.2 ∧ redMate p r.val.1 = r.val.2 := by
  rw [← redList_mate]
  exact (packing (redList p)).2.1 r.val (List.mem_toFinset.mp r.property)

private theorem dartPick_injective (p : PositionedPairing n) : Function.Injective (dartPick p) := by
  rintro (r|b) (s|t) eq
  · have h : r.val.1=s.val.1 := (redPos_strict p).injective eq
    have h' : r.val.2=s.val.2 :=
      (red_ordered p r).2.symm.trans ((congrArg (redMate p) h).trans (red_ordered p s).2)
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h h'))
  · have bt := (Finset.mem_filter.mp t.property).1
    change redPos p r.val.1 = t.val at eq
    exact (redPos_red p r.val.1 (eq.symm ▸ bt)).elim
  · have bb := (Finset.mem_filter.mp b.property).1
    change b.val = redPos p s.val.1 at eq
    exact (redPos_red p s.val.1 (eq ▸ bb)).elim
  · exact congrArg Sum.inr (Subtype.ext eq)

private theorem dartPick_lt (p : PositionedPairing n) (v : RedNode p ⊕ BlueNode p) :
    dartPick p v < p.val.partner (dartPick p v) := by
  cases v with
  | inl r =>
    change redPos p r.val.1 < p.val.partner (redPos p r.val.1)
    rw [← redPos_mate,(red_ordered p r).2]
    exact redPos_strict p (red_ordered p r).1
  | inr b => exact (Finset.mem_filter.mp b.property).2

private theorem dartPick_cover (p : PositionedPairing n) (x : Dart n) :
    ∃ v, x=dartPick p v ∨ x=p.val.partner (dartPick p v) := by
  classical
  have ai (z : Dart n) : p.val.partner (p.val.partner z)=z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  by_cases xt : x∈p.val.blue
  · by_cases sm : x < p.val.partner x
    · exact ⟨.inr ⟨x,Finset.mem_filter.mpr ⟨xt,sm⟩⟩,.inl rfl⟩
    · have lt := lt_of_le_of_ne (le_of_not_gt sm) (p.free x)
      have mem : p.val.partner x ∈ blueReps p :=
        Finset.mem_filter.mpr ⟨(p.val.stable x).1 xt,by simpa [ai] using lt⟩
      exact ⟨.inr ⟨_,mem⟩,.inr (ai x).symm⟩
  · obtain ⟨i,rfl⟩ := (redPos_range p x).2 xt
    obtain ⟨e,em,lo|hi⟩ := (packing (redList p)).2.2 i
    · exact ⟨.inl ⟨e,List.mem_toFinset.mpr em⟩,.inl (congrArg (redPos p) lo.symm)⟩
    · let r : RedNode p := ⟨e,List.mem_toFinset.mpr em⟩
      refine ⟨.inl r,.inr ?_⟩
      change redPos p i = p.val.partner (redPos p e.1)
      rw [← redPos_mate,← hi]
      exact congrArg (redPos p) (red_ordered p r).2.symm

private def Rtouch (p : PositionedPairing n) (r : RedNode p) (b : BlueNode p) : Prop :=
  meets r.val (blueType p b.val)=true
private def Rcross (p : PositionedPairing n) (r s : RedNode p) : Prop := cross r.val s.val=true

private theorem dartPick_adj (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    (v w : RedNode p ⊕ BlueNode p) :
    Cross (N:=2*(n+2)+1) p.val.partner (dartPick p v) (dartPick p w) ↔
      ExpandedAdj (Rcross p) (Rtouch p) v w := by
  have joint (r : RedNode p) (b : BlueNode p) :
      Cross (N:=2*(n+2)+1) p.val.partner b.val (redPos p r.val.1) ↔ Rtouch p r b := by
    change Alternates _ _ _ (p.val.partner (redPos p r.val.1)).val ↔ _
    rw [← redPos_mate,(red_ordered p r).2]
    obtain ⟨bt,lt⟩ := Finset.mem_filter.mp b.property
    exact blue_red_iff_meets p bt ((p.val.stable _).1 bt) lt.le _ _
  cases v with
  | inl r =>
    cases w with
    | inl s =>
      change Alternates _ (p.val.partner (redPos p r.val.1)).val _
        (p.val.partner (redPos p s.val.1)).val ↔ _
      rw [← redPos_mate,← redPos_mate,(red_ordered p r).2,(red_ordered p s).2]
      exact red_red_iff_cross p (red_ordered p r).1 (red_ordered p s).1
    | inr b => exact ⟨fun h => (joint r b).1 ⟨h.2,h.1⟩,
        fun h => let a := (joint r b).2 h; ⟨a.2,a.1⟩⟩
  | inr b =>
    cases w with
    | inl r => exact joint r b
    | inr t =>
      exact ⟨fun h => plan _ (Finset.mem_filter.mp b.property).1 _
        (Finset.mem_filter.mp t.property).1 h,False.elim⟩

/-- Boolean support connectivity, with each occupied type listed once or more,
is exactly connectivity of the full matching's dart-level chord graph. -/
theorem joined_iff_chordConnected (p : PositionedPairing n)
    (plan : BluePlanar p.val.partner p.val.blue) (B : List Edge)
    (supp : B.toFinset = blueSupport p) :
    joined (redList p).val B = true ↔ ChordConnected (N:=2*(n+2)+1) p.val.partner := by
  classical
  have ai (z : Dart n) : p.val.partner (p.val.partner z)=z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  have count : Fintype.card (RedNode p)=3 := by
    rw [Fintype.card_coe]; exact (packing (redList p)).1
  have sym {r s : RedNode p} (h : Rcross p r s) : Rcross p s r := by
    simpa [Rcross,cross,Bool.or_comm] using h
  rw [projection_connected _ ai (dartPick p) (dartPick_injective p) (dartPick_lt p)
    (dartPick_cover p) _ (dartPick_adj p plan),three_red_compression count _ sym]
  have bmem (e : Edge) : e∈B ↔ ∃ b : BlueNode p, blueType p b.val=e := by
    rw [← List.mem_toFinset,supp,blueSupport,Finset.mem_image]
    exact ⟨fun ⟨x,mem,h⟩ => ⟨⟨x,mem⟩,h⟩,fun ⟨b,h⟩ => ⟨b.val,b.property,h⟩⟩
  have rmem (e : Edge) : e∈(redList p).val ↔ ∃ r : RedNode p, r.val=e := by
    exact ⟨fun e => ⟨⟨_,List.mem_toFinset.mpr e⟩,rfl⟩,fun ⟨r,h⟩ => h ▸ List.mem_toFinset.mp r.property⟩
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨cover,link⟩
    constructor
    · intro b
      obtain ⟨e,hm,mt⟩ := cover _ ((bmem _).2 ⟨b,rfl⟩)
      exact ⟨⟨e,List.mem_toFinset.mpr hm⟩,mt⟩
    · intro r
      obtain ⟨s,sm,ne,edge|⟨b,bm,br,bs⟩⟩ := link r.val (List.mem_toFinset.mp r.property)
      · exact ⟨⟨s,List.mem_toFinset.mpr sm⟩,fun eq => ne (congrArg Subtype.val eq),.inl edge⟩
      · obtain ⟨t,rfl⟩ := (bmem _).1 bm
        exact ⟨⟨s,List.mem_toFinset.mpr sm⟩,fun eq => ne (congrArg Subtype.val eq),.inr ⟨t,br,bs⟩⟩
  · rintro ⟨cover,link⟩
    constructor
    · intro b bm
      obtain ⟨t,rfl⟩ := (bmem _).1 bm
      obtain ⟨r,h⟩ := cover t
      exact ⟨r.val,List.mem_toFinset.mp r.property,h⟩
    · intro r rm
      obtain ⟨s,ne,edge|⟨t,rt,st⟩⟩ := link ⟨r,List.mem_toFinset.mpr rm⟩
      · exact ⟨s.val,List.mem_toFinset.mp s.property,fun eq => ne (Subtype.ext eq),.inl edge⟩
      · exact ⟨s.val,List.mem_toFinset.mp s.property,fun eq => ne (Subtype.ext eq),
          .inr ⟨_,(bmem _).2 ⟨t,rfl⟩,rt,st⟩⟩

theorem support_strict (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    (conn : ChordConnected (N:=2*(n+2)+1) p.val.partner) (e : Edge) (he : e∈blueSupport p) :
    e.1<e.2 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  exact lt_of_le_of_ne (blueType_ordered p hx) (distinct_blue_gaps p plan conn (Finset.mem_filter.mp hx).1)

theorem support_noninterleaving (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    {e f : Edge} (he : e∈blueSupport p) (hf : f∈blueSupport p) : cross e f=false := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
  apply Bool.eq_false_iff.mpr
  intro c
  exact plan x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    (coarse_cross_forces_cross p c)

#print axioms joined_iff_chordConnected
#print axioms support_noninterleaving
end A006415.ChordProof
