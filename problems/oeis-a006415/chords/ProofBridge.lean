import RootLabels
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

end A006415
