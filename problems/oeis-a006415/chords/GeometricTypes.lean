import WeightedSupports
import Mathlib.Data.Finset.Sort

namespace A006415.SixSlots

/-- All admissible blue supports have at most three diagonals plus six sides. -/
theorem diagonal_length_bound :
    ((supports (edges.filter fun e => !boundary e)).all fun b => b.length ≤ 3) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem actual_diagonals :
    ∀ j : Fin 10, ∀ d : diagonalEntries j,
      d.val.2.toFinset.card = j ∧ Disjoint d.val.2.toFinset hexSides := by decide

def occupied {k : Fin 10} (s : Shape k) : Finset Edge :=
  s.2.1.val.2.toFinset ∪ s.2.2.val

theorem occupied_card {k : Fin 10} (s : Shape k) : (occupied s).card = k := by
  obtain ⟨j,d,b⟩ := s
  have hj : j.val < 10 := by have := j.isLt; have := k.isLt; omega
  obtain ⟨hd, hs⟩ := actual_diagonals ⟨j.val,hj⟩ d
  obtain ⟨hb, hc⟩ := Finset.mem_powersetCard.mp b.prop
  simp only [occupied, Finset.card_union_of_disjoint (hs.mono_right hb), hd, hc]
  have := j.isLt
  omega

private def edgeCode (e : Edge) : Nat := 6*e.1.val + e.2.val

private theorem edgeCode_injective : Function.Injective edgeCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 6*a.val + b.val = 6*c.val + d.val at h
  have := b.isLt
  have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

/-- Identify the k multiplicity indices with the actual geometric blue types,
    in lexicographic order by their two gap indices. -/
def indexOccupied {k : Fin 10} (s : Shape k) : Fin k ≃ (occupied s) := by
  letI : LinearOrder Edge := LinearOrder.lift' edgeCode edgeCode_injective
  exact ((occupied s).orderIsoOfFin (occupied_card s)).toEquiv

def edgeMultiplicity {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) : Nat :=
  multiplicity w.2.2 ((indexOccupied w.2.1).symm e)

theorem edgeMultiplicity_pos {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) :
    0 < edgeMultiplicity w e := multiplicity_pos _ _

theorem edgeMultiplicity_total {n : Nat} (w : WeightedSupport n) :
    ∑ e, edgeMultiplicity w e = n := by
  rw [← (indexOccupied w.2.1).sum_comp]
  simpa [edgeMultiplicity] using multiplicity_total w.2.2

#print axioms weightedSupport_irvine
#print axioms edgeMultiplicity_total

end A006415.SixSlots
