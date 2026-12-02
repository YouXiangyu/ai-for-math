import RedProjection
import GeometricTypes

namespace A006415.ChordProof
open Equiv SixSlots

variable {n : ℕ}

/-- One representative of every blue chord, chosen by its lesser dart. -/
def blueReps (p : PositionedPairing n) : Finset (Dart n) := Audit.smallEnds p.val.partner p.val.blue

/-- This is an ordered pair on representatives since gap is monotone. -/
def blueType (p : PositionedPairing n) (x : Dart n) : Edge :=
  (gap p x,gap p (p.val.partner x))

def blueSupport (p : PositionedPairing n) : Finset Edge := (blueReps p).image (blueType p)

def blueFiber (p : PositionedPairing n) (e : Edge) : Finset (Dart n) :=
  (blueReps p).filter fun x => blueType p x = e

def blueMultiplicity (p : PositionedPairing n) (e : Edge) : ℕ := (blueFiber p e).card

theorem blueReps_card (p : PositionedPairing n) : (blueReps p).card = n := by
  have hi (z : Dart n) : p.val.partner (p.val.partner z) = z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  have h := Audit.twice_smallEnds p.val.partner p.val.blue hi p.free p.val.stable
  rw [p.blueCard] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem blueType_ordered (p : PositionedPairing n) {x : Dart n} (hx : x ∈ blueReps p) :
    (blueType p x).1 ≤ (blueType p x).2 :=
  gap_monotone p (Finset.mem_filter.mp hx).2.le

theorem mem_blueSupport (p : PositionedPairing n) (e : Edge) :
    e ∈ blueSupport p ↔ 0 < blueMultiplicity p e := by
  simp only [blueSupport,blueMultiplicity,blueFiber,Finset.card_pos,Finset.Nonempty,
    Finset.mem_image,Finset.mem_filter]

theorem blueMultiplicity_sum (p : PositionedPairing n) :
    ∑ e ∈ blueSupport p, blueMultiplicity p e = n := by
  change ∑ e ∈ (blueReps p).image (blueType p), ((blueReps p).filter fun x => blueType p x = e).card = n
  rw [← Finset.card_eq_sum_card_image, blueReps_card]

end A006415.ChordProof
