import ProofBridge
import ForwardMap
import ReverseMap

namespace A006415

/-- Sean A. Irvine's formula for every n, using the independent count
of valid rooted toroidal maps with a distinguished spanning tree. -/
theorem irvine_conjecture : IrvineConjecture :=
  irvine_of_diagram_embeddings
    (fun n => ⟨ChordProof.toWeight n, ChordProof.toWeight_injective n⟩)
    (fun n => ⟨SixSlots.expandedDiagram, SixSlots.expandedDiagram_injective n⟩)

/-- The same conclusion with both sides expanded to the public parameters. -/
theorem mapCount_formula (n : ℕ) :
    mapCount n =
      4 * (n + 4).choose 4 + 84 * (n + 4).choose 5 +
      456 * (n + 4).choose 6 + 996 * (n + 4).choose 7 +
      950 * (n + 4).choose 8 + 330 * (n + 4).choose 9 :=
  irvine_conjecture n

end A006415
