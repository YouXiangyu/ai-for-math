import ReadCopies
import DiagramRigidity
import DiagramGeometry
import RecoverShape

namespace A006415.ChordProof
open SixSlots

/-- The actual red matching and positive blue copy counts of an arbitrary
valid diagram occur in the checked finite weighted-support family. -/
theorem diagram_weight_exists {n : ℕ} (d : RedDiagrams n) :
    ∃ w : WeightedSupport n, redPattern w = (redList d.positioned).val ∧
      weightAt w = blueMultiplicity d.positioned := by
  obtain ⟨ordered,planar,joined⟩ := diagram_support_admissible d
  obtain ⟨k,s,ho,hr⟩ := shape_of_admissible _ _ (redList_toroidal d) ordered planar joined
  exact ⟨weightFromShape _ s ho,(weightFromShape_red _ s ho).trans hr,weightFromShape_counts _ s ho⟩

noncomputable def toWeight (n : ℕ) (d : RedDiagrams n) : WeightedSupport n :=
  Classical.choose (diagram_weight_exists d)

theorem toWeight_red {n : ℕ} (d : RedDiagrams n) :
    redPattern (toWeight n d) = (redList d.positioned).val :=
  (Classical.choose_spec (diagram_weight_exists d)).1

theorem toWeight_counts {n : ℕ} (d : RedDiagrams n) :
    weightAt (toWeight n d) = blueMultiplicity d.positioned :=
  (Classical.choose_spec (diagram_weight_exists d)).2

/-- No two canonically numbered red-rooted map diagrams yield the same
weighted six-gap support. This gives the original counting upper bound. -/
theorem toWeight_injective (n : ℕ) : Function.Injective (toWeight n) := by
  intro d e he
  obtain ⟨dp,dc⟩ := diagram_geometry d
  obtain ⟨ep,ec⟩ := diagram_geometry e
  have sd : Separate d.positioned := fun _ h => distinct_blue_gaps d.positioned dp dc h
  have se : Separate e.positioned := fun _ h => distinct_blue_gaps e.positioned ep ec h
  have red := (toWeight_red d).symm.trans ((congrArg redPattern he).trans (toWeight_red e))
  have counts := (toWeight_counts d).symm.trans ((congrArg weightAt he).trans (toWeight_counts e))
  have mates : redMate d.positioned = redMate e.positioned := by
    funext i
    exact (redList_mate _ i).symm.trans ((congrArg (fun r => pairMate r i) red).trans (redList_mate _ i))
  exact Subtype.ext (pairing_rigid d.positioned e.positioned sd se dp ep mates counts)

#print axioms toWeight_injective
end A006415.ChordProof
