import ExpansionInjective
import BlueTree
import ProjectedCensus
import BlueSupport

namespace A006415.SixSlots
open ChordProof

theorem ends_increasing {n : Nat} (w : WeightedSupport n) (c : CopyOf w) :
    (indexedEnds w c).1 < (indexedEnds w c).2 :=
  (numbering_lt _ _ _).mpr (Or.inl (block_order c.1.val ((occupied_rules _).1 _ c.1.prop)))

private theorem orient_cross (a b c d : Nat) (u v : Bool) (ab : a<b) (cd : c<d)
    (h : Audit.Alternates (if u then b else a) (if u then a else b)
      (if v then d else c) (if v then c else d)) :
    a<c ∧ c<b ∧ b<d ∨ c<a ∧ a<d ∧ d<b := by
  cases u <;> cases v <;> simp [Audit.Alternates, Audit.Between] at h <;> omega

theorem generated_planar {n : Nat} (w : WeightedSupport n) :
    Audit.BluePlanar (positioned w).val.partner (positioned w).val.blue := by
  intro x hx y hy hc
  obtain ⟨⟨c,u⟩,h₁⟩ := (blueCopyEquiv w).surjective ⟨x,hx⟩
  obtain ⟨⟨d,v⟩,h₂⟩ := (blueCopyEquiv w).surjective ⟨y,hy⟩
  have xx : contourNumbering w (.inr (c,u)) = x := congrArg Subtype.val h₁
  have yy : contourNumbering w (.inr (d,v)) = y := congrArg Subtype.val h₂
  subst x; subst y
  change Audit.Alternates _ (geometricPartner w _).val _ (geometricPartner w _).val at hc
  rw [partner_index,partner_index] at hc
  apply numbered_blue_noncrossing w c d
  apply orient_cross _ _ _ _ u v (ends_increasing w c) (ends_increasing w d)
  cases u <;> cases v <;> exact hc

private theorem occurrence {n} (w : WeightedSupport n) (c : CopyOf w) (t : Bool) :
    blueType (positioned w) (contourNumbering w (.inr (c,t))) =
      if t then (c.1.val.2,c.1.val.1) else c.1.val := by
  unfold blueType
  change (_,gap _ (geometricPartner w _)) = _
  rw [partner_index,gap_generated,gap_generated]
  cases t <;> rfl

theorem support_generated {n : Nat} (w : WeightedSupport n) :
    blueSupport (positioned w) = occupied w.2.1 := by
  ext e
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨c,t⟩,he⟩ := (blueCopyEquiv w).surjective ⟨z,hb⟩
    have h₁ : contourNumbering w (.inr (c,t)) = z := congrArg Subtype.val he
    subst z
    rw [occurrence]
    change _ < geometricPartner w _ at hl
    rw [partner_index] at hl
    cases t
    · exact c.1.prop
    · exact (lt_asymm (ends_increasing w c) hl).elim
  · intro he
    let a : occupied w.2.1 := ⟨e,he⟩
    let c : CopyOf w := ⟨a,⟨0,edgeMultiplicity_pos w a⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨contourNumbering w (.inr (c,false)), Finset.mem_filter.mpr ⟨(blue_index _ _).2 rfl,?_⟩,?_⟩
    · change _ < geometricPartner w _
      rw [partner_index]
      exact ends_increasing w c
    · rw [occurrence]
      rfl

private theorem geomFacts {n : Nat} (w : WeightedSupport n) :
    redPattern w ∈ torusReds ∧ joined (redPattern w) w.2.1.2.1.val.2 = true := by
  have h := w.2.1.2.1.prop
  simp only [diagonalEntries,List.mem_toFinset,List.mem_flatMap,List.mem_map,
    List.mem_filter,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨r,hr,b,⟨_,_,hjoin⟩,he⟩ := h
  have h₁ : r = redPattern w := congrArg Prod.fst he
  have h₂ : b = w.2.1.2.1.val.2 := congrArg Prod.snd he
  exact ⟨h₁ ▸ hr,h₁ ▸ h₂ ▸ hjoin⟩

theorem faces_generated {n : Nat} (w : WeightedSupport n) :
    cycles ((toColoredPairing w).decode.rotation * (toColoredPairing w).partner) = 2 := by
  change cycles ((positioned w).val.decode.rotation * (positioned w).val.partner) = 2
  rw [faces_of_mate (positioned w) (redPattern w) (redMate_generated w)]
  exact beq_iff_eq.mp (List.mem_filter.mp (geomFacts w).1).2

theorem redList_generated {n : Nat} (w : WeightedSupport n) :
    (redList (positioned w)).val = redPattern w := by
  let r : reds.toFinset := ⟨_,List.mem_toFinset.mpr (List.mem_filter.mp (geomFacts w).1).1⟩
  exact congrArg Subtype.val ((representative_of_mate _ (redMate_involutive (positioned w)) (redMate_ne _)).unique (y₁ := redList _) (y₂ := r) (redList_mate _) (fun i => (redMate_generated w i).symm))

noncomputable def allSupportEdges {n : Nat} (w : WeightedSupport n) : List Edge :=
  w.2.1.2.1.val.2 ++ w.2.1.2.2.val.toList

theorem allSupportEdges_set {n : Nat} (w : WeightedSupport n) :
    (allSupportEdges w).toFinset = blueSupport (positioned w) := by
  rw [support_generated]
  simp [allSupportEdges, occupied]

private theorem joined_append (r b t : List Edge) (h : joined r b = true)
    (ht : ∀ f∈t, (r.any fun e => meets e f) = true) : joined r (b++t) = true := by
  simp only [joined,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,List.mem_append] at *
  grind

set_option maxRecDepth 100000 in
private theorem side_hits : ∀ r : torusReds.toFinset, ∀ e : hexSides,
    (r.val.any fun f => meets f e.val) = true := by decide

theorem joined_generated {n : Nat} (w : WeightedSupport n) :
    joined (redList (positioned w)).val (allSupportEdges w) = true := by
  rw [redList_generated]
  apply joined_append _ _ _ (geomFacts w).2
  intro f hf
  have hs := (Finset.mem_powersetCard.mp w.2.1.2.2.prop).1 (Finset.mem_toList.mp hf)
  exact side_hits ⟨_,List.mem_toFinset.mpr (geomFacts w).1⟩ ⟨f,hs⟩

end A006415.SixSlots
