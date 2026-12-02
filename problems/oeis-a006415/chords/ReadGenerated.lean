import BuildPairing
import RedProjection
import Mathlib.Order.Hom.Set

namespace A006415.SixSlots
open ChordProof

def positioned {n : Nat} (w : WeightedSupport n) : PositionedPairing n :=
  ⟨toColoredPairing w, expanded_partner_fixedpoint_free w, blue_card w, root_red w⟩

private theorem red_index_strict {n : Nat} (w : WeightedSupport n) :
    StrictMono (fun i : Slot => contourNumbering w (.inl i)) := by
  intro a b h
  change a.val < b.val at h
  rw [numbering_lt]
  simp only [before, position, block]
  omega

private noncomputable def rawRedIso {n : Nat} (w : WeightedSupport n) :
    Slot ≃o redPositions (positioned w) := by
  let f (i : Slot) : redPositions (positioned w) :=
    ⟨contourNumbering w (.inl i), Finset.mem_compl.mpr (by
      change contourNumbering w (.inl i) ∉ geometricBlue w
      rw [blue_index]; exact Bool.noConfusion)⟩
  have hm : StrictMono f := red_index_strict w
  have onto : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    rcases p with i|p
    · exact ⟨i,rfl⟩
    · have h := Finset.mem_compl.mp hz
      change contourNumbering w (.inr p) ∉ geometricBlue w at h
      exact (h ((blue_index _ _).2 rfl)).elim
  exact { Equiv.ofBijective f ⟨hm.injective,onto⟩ with map_rel_iff' := hm.le_iff_le }

theorem redPos_generated {n : Nat} (w : WeightedSupport n) (i : Slot) :
    redPos (positioned w) i = contourNumbering w (.inl i) := by
  have h := Subsingleton.elim (redOrder (positioned w)) (rawRedIso w)
  exact congrArg (fun e : Slot ≃o redPositions (positioned w) => (e i).val) h

theorem redMate_generated {n : Nat} (w : WeightedSupport n) (i : Slot) :
    redMate (positioned w) i = pairMate (redPattern w) i := by
  apply (redPos_strict (positioned w)).injective
  rw [redPos_mate,redPos_generated,redPos_generated]
  exact partner_index _ _

/-- Each red endpoint and its immediately following blue events are exactly
    the points with the given quotient on dividing the first coordinate by six. -/
def eventGap {n : Nat} (w : WeightedSupport n) : ContourDart w → Slot
  | .inl i => i
  | .inr (p,false) => p.1.val.1
  | .inr (p,true) => p.1.val.2

private theorem source_event {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    (position w p).1 / 6 = (eventGap w p).val := by
  rcases p with i|⟨p,t⟩
  · exact block_source i i
  · cases t <;> apply block_source

theorem gap_generated {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    gap (positioned w) (contourNumbering w p) = eventGap w p := by
  have iffFor (i : Slot) :
      i ≤ gap (positioned w) (contourNumbering w p) ↔ i ≤ eventGap w p := by
    rw [← redPos_le_iff, redPos_generated, ← not_lt, numbering_lt]
    have h := source_event w p
    change ¬((position w p).1 < block i i ∨ (position w p).1 = block i i ∧ (position w p).2 < 0) ↔ i.val ≤ (eventGap w p).val
    have hi : block i i = 6*i.val := by unfold block; omega
    rw [hi]
    omega
  exact le_antisymm ((iffFor _).mp le_rfl) ((iffFor _).mpr le_rfl)

end A006415.SixSlots
