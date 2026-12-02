import GeometricTypes

namespace A006415.SixSlots

/- The red generator enumerates exactly all three-edge perfect matchings of
    the six labelled endpoints, as an equality of sets of edge sets. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem red_pairings_complete :
    (reds.map List.toFinset).toFinset =
    (edges.toFinset.powersetCard 3).filter (fun s => ∀ i : Slot,
      (s.filter fun e => e.1 = i ∨ e.2 = i).card = 1) := by decide

def diagonals : List Edge := edges.filter fun e => !boundary e

/- The support generator enumerates exactly the pairwise noncrossing subsets. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonal_supports_complete :
    ((supports diagonals).map List.toFinset).toFinset =
      diagonals.toFinset.powerset.filter (fun s =>
        ∀ e ∈ s, ∀ f ∈ s, cross e f = false) := by decide

theorem duplicate_free : (reds.map List.toFinset).Nodup ∧
    ((supports diagonals).map List.toFinset).Nodup := by decide

#print axioms red_pairings_complete
#print axioms diagonal_supports_complete

end A006415.SixSlots
