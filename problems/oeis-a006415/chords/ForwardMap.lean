import ValidSupport
import GapJoined

namespace A006415.SixSlots
open ChordProof

theorem expanded_valid {n : Nat} (w : WeightedSupport n) : (toColoredPairing w).decode.Valid :=
  valid_of_crossing_connected w ((joined_iff_chordConnected (positioned w) (generated_planar w)
     (allSupportEdges w) (allSupportEdges_set w)).mp (joined_generated w))

def expandedDiagram {n : Nat} (w : WeightedSupport n) : RedDiagrams n :=
  ⟨toColoredPairing w, expanded_valid w, root_red w⟩

theorem expandedDiagram_injective (n : Nat) : Function.Injective (@expandedDiagram n) :=
  fun _ _ h => toColoredPairing_injective n (congrArg Subtype.val h)

theorem support_le_diagrams (n : Nat) : Nat.card (WeightedSupport n) ≤ Nat.card (RedDiagrams n) := by
  let _ : Finite (RedDiagrams n) := Finite.of_equiv _ (redClassEquivDiagram n)
  exact Nat.card_le_card_of_injective _ (expandedDiagram_injective n)

theorem irvine_le_mapCount (n : Nat) : irvine n ≤ mapCount n := by
  have h := support_le_diagrams n
  rw [← Nat.card_congr (redClassEquivDiagram n)] at h
  have hm := Nat.mul_le_mul_left (2*n+6) h
  rw [weightedSupport_irvine] at hm
  have hr := red_root_ratio n
  nlinarith only [hm,hr]

#print axioms irvine_le_mapCount
#print axioms expanded_valid
#print axioms support_le_diagrams

end A006415.SixSlots
