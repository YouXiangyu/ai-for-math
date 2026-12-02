import Canonical
import WeightedSupports

namespace A006415

/-- This is the remaining cardinality identification for the original dart definition.
The two data types count actual objects: rooted map orbits and weighted hexagon supports. -/
theorem irvine_iff_red_models :
    IrvineConjecture ↔ ∀ n, Nat.card (ChordProof.RedRootedClasses n) =
      Nat.card (SixSlots.WeightedSupport n) := by
  constructor
  · intro h n
    have left := ChordProof.red_root_ratio n
    rw [h n] at left
    have right := SixSlots.weightedSupport_irvine n
    have size : 2 * (n + 3) = 2*n + 6 := by omega
    rw [size] at left
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*n + 6) (left.symm.trans right.symm)
  · intro h n
    have left := ChordProof.red_root_ratio n
    have size : 2 * (n + 3) = 2*n + 6 := by omega
    rw [size, h n] at left
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (left.trans (SixSlots.weightedSupport_irvine n))

/-- The contour is now normalized at the actual red root. No choice of
a numbering remains among the hypotheses of this criterion. -/
theorem irvine_iff_contour_support :
    IrvineConjecture ↔ ∀ n, Nat.card (ChordProof.RedDiagrams n) =
      Nat.card (SixSlots.WeightedSupport n) := by
  rw [irvine_iff_red_models]
  apply forall_congr'
  intro n
  rw [Nat.card_congr (ChordProof.redClassEquivDiagram n)]

/-- Two injections between the concrete models suffice; their implementations
need not make definitionally identical choices of proofs or finite orders. -/
theorem irvine_of_diagram_embeddings
    (read : ∀ n, ChordProof.RedDiagrams n ↪ SixSlots.WeightedSupport n)
    (expand : ∀ n, SixSlots.WeightedSupport n ↪ ChordProof.RedDiagrams n) :
    IrvineConjecture := by
  apply irvine_iff_contour_support.mpr
  intro n
  let : Finite (ChordProof.RedDiagrams n) := Finite.of_injective
    (ChordProof.redClassEquivDiagram n).symm (ChordProof.redClassEquivDiagram n).symm.injective
  exact le_antisymm (Nat.card_le_card_of_injective (read n) (read n).injective)
    (Nat.card_le_card_of_injective (expand n) (expand n).injective)

end A006415
