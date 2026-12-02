import ReadGenerated
import WeightedExt

namespace A006415.SixSlots
open ChordProof

abbrev BlueStarters {n : Nat} (p : PositionedPairing n) (e : Edge) :=
  {z : Dart n // z ∈ p.val.blue ∧ gap p z = e.1 ∧ gap p (p.val.partner z) = e.2}

noncomputable def readWeight {n : Nat} (p : PositionedPairing n) (e : Edge) : Nat :=
  if e.1 < e.2 then Nat.card (BlueStarters p e) else 0

abbrev InFiber {n : Nat} (w : WeightedSupport n) (e : Edge) :=
  {c : CopyOf w // c.1.val = e}

noncomputable def starterEquiv {n : Nat} (w : WeightedSupport n) (e : Edge) (oe : e.1 < e.2) :
    InFiber w e ≃ BlueStarters (positioned w) e := by
  let f (t : InFiber w e) : BlueStarters (positioned w) e := ⟨contourNumbering w (.inr (t.val,false)),by
    refine ⟨(blue_index _ _).2 rfl, ?_, ?_⟩
    · rw [gap_generated]
      exact congrArg Prod.fst t.prop
    · change gap (positioned w) (geometricPartner w _) = e.2
      rw [partner_index, gap_generated]
      exact congrArg Prod.snd t.prop⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h₁ := (contourNumbering w).injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj h₁))
  · rintro ⟨z,hz,ha,hb⟩
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    change contourNumbering w p ∈ geometricBlue w at hz
    rw [blue_index] at hz
    change gap (positioned w) (geometricPartner w _) = _ at hb
    rw [partner_index,gap_generated] at hb
    rw [gap_generated] at ha
    rcases p with r|⟨c,t⟩
    · simp at hz
    · cases t
      · exact ⟨⟨c,Prod.ext ha hb⟩,rfl⟩
      · have hc := (occupied_rules _).1 _ c.1.prop
        change c.1.val.2 = e.1 at ha
        change c.1.val.1 = e.2 at hb
        rw [ha,hb] at hc
        exact (lt_asymm oe hc).elim

private theorem fiber_count {n : Nat} (w : WeightedSupport n) (e : Edge) :
    Nat.card (InFiber w e) = weightAt w e := by
  by_cases he : e ∈ occupied w.2.1
  · let a : occupied w.2.1 := ⟨e,he⟩
    have hf (c : CopyOf w) : c.1.val = e ↔ c.1 = a := by exact ⟨fun x => Subtype.ext x, fun x => congrArg Subtype.val x⟩
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hf).trans (Equiv.sigmaSubtype a))]
    simp [weightAt,he,a]
  · have : IsEmpty (InFiber w e) := ⟨fun t => he (t.prop ▸ t.val.1.prop)⟩
    simp [weightAt, he]

theorem readWeight_generated {n : Nat} (w : WeightedSupport n) (e : Edge) :
    readWeight (positioned w) e = weightAt w e := by
  by_cases he : e.1 < e.2
  · rw [readWeight, if_pos he, ← Nat.card_congr (starterEquiv w e he), fiber_count]
  · have h : e ∉ occupied w.2.1 := fun h => he ((occupied_rules _).1 _ h)
    simp [readWeight,he,weightAt,h]

private theorem redPattern_mem {n : Nat} (w : WeightedSupport n) : redPattern w ∈ reds := by
  have h := w.2.1.2.1.prop
  simp only [diagonalEntries, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r,hr,b,_,he⟩ := h
  have h₁ : r = redPattern w := congrArg Prod.fst he
  exact h₁ ▸ (List.mem_filter.mp hr).1

private theorem redLists_unique :
    ∀ r s : reds.toFinset, (∀ i, pairMate r.val i = pairMate s.val i) → r=s := by decide

private theorem positioned_ext {n} (p q : PositionedPairing n) (h : p.val = q.val) : p = q := by
  cases p with | mk p hp hc hr =>
    cases q with | mk q hq hn hs =>
      cases h
      rfl

theorem toColoredPairing_injective (n : Nat) : Function.Injective (@toColoredPairing n) := by
  intro u v h
  have hp : positioned u = positioned v := positioned_ext _ _ h
  apply weighted_ext
  · have hh : ∀ i, pairMate (redPattern u) i = pairMate (redPattern v) i := by
      intro i
      rw [← redMate_generated, ← redMate_generated, hp]
    exact congrArg Subtype.val (redLists_unique
      ⟨_, List.mem_toFinset.mpr (redPattern_mem u)⟩
      ⟨_, List.mem_toFinset.mpr (redPattern_mem v)⟩ hh)
  · funext e
    rw [← readWeight_generated, ← readWeight_generated, hp]

end A006415.SixSlots
