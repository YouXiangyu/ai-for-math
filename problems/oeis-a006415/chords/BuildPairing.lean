import ExpandedContour
import Canonical

namespace A006415.SixSlots

def redPattern {n : Nat} (w : WeightedSupport n) : List Edge := w.2.1.2.1.val.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem red_rules : ∀ j : Fin 10, ∀ d : diagonalEntries j,
    ∀ i : Slot, pairMate d.val.1 (pairMate d.val.1 i) = i ∧ pairMate d.val.1 i ≠ i := by decide

private theorem red_rule {n : Nat} (w : WeightedSupport n) (i : Slot) :
    pairMate (redPattern w) (pairMate (redPattern w) i) = i ∧ pairMate (redPattern w) i ≠ i := by
  have hj : w.2.1.1.val < 10 := by
    have := w.2.1.1.isLt
    have := w.1.isLt
    omega
  exact red_rules ⟨w.2.1.1.val,hj⟩ w.2.1.2.1 i

def flipDart {n : Nat} (w : WeightedSupport n) : ContourDart w → ContourDart w
  | .inl r => .inl (pairMate (redPattern w) r)
  | .inr (p,t) => .inr (p,!t)

theorem flip_twice {n : Nat} (w : WeightedSupport n) : Function.Involutive (flipDart w) := by
  rintro (r|⟨p,t⟩)
  · exact congrArg Sum.inl (red_rule w r).1
  · cases t <;> rfl

theorem flip_ne {n : Nat} (w : WeightedSupport n) (x : ContourDart w) : flipDart w x ≠ x := by
  rcases x with r|⟨p,t⟩
  · intro h
    exact (red_rule w r).2 (Sum.inl.inj h)
  · cases t <;> simp [flipDart]

def geometricPartner {n : Nat} (w : WeightedSupport n) : Equiv.Perm (Dart n) :=
  let e := contourNumbering w
  let f : Equiv.Perm (ContourDart w) := ⟨_,_,flip_twice w,flip_twice w⟩
  e.symm.trans (f.trans e)

@[simp] theorem partner_index {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    geometricPartner w (contourNumbering w p) = contourNumbering w (flipDart w p) := by
  simp [geometricPartner]
  rfl

def geometricBlue {n : Nat} (w : WeightedSupport n) : Finset (Dart n) :=
  Finset.univ.filter fun z => ((contourNumbering w).symm z).isRight

@[simp] theorem blue_index {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    contourNumbering w p ∈ geometricBlue w ↔ p.isRight := by simp [geometricBlue]

def toColoredPairing {n : Nat} (w : WeightedSupport n) : ChordProof.ColoredPairing n where
  partner := geometricPartner w
  blue := geometricBlue w
  invol := by
    apply Equiv.ext
    intro z
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    simp [Equiv.Perm.mul_apply, flip_twice w p]
  stable := by
    intro z
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    rw [partner_index, blue_index, blue_index]
    rcases p with r|⟨p,t⟩ <;> rfl

theorem contour_zero {n : Nat} (w : WeightedSupport n) :
    contourNumbering w (.inl 0) = 0 := by
  let _ := contourOrder w
  let e := (monoEquivOfFin _ (contour_card w)).symm
  change e (Sum.inl 0) = 0
  apply le_antisymm _ (Fin.zero_le _)
  have hmin (d : ContourDart w) : Sum.inl 0 ≤ d := by
    change toLex (position w (.inl 0)) ≤ toLex (position w d)
    rw [Prod.Lex.toLex_le_toLex]
    change (0 < (position w d).1 ∨ 0 = (position w d).1 ∧ 0 ≤ (position w d).2)
    omega
  simpa using e.monotone (hmin (e.symm 0))

theorem root_red {n : Nat} (w : WeightedSupport n) : 0 ∉ (toColoredPairing w).blue := by
  change 0 ∉ geometricBlue w
  rw [← contour_zero w, blue_index]
  exact Bool.noConfusion

theorem expanded_partner_fixedpoint_free {n : Nat} (w : WeightedSupport n) (x : Dart n) :
    (toColoredPairing w).partner x ≠ x := by
  obtain ⟨p,rfl⟩ := (contourNumbering w).surjective x
  simpa [toColoredPairing] using flip_ne w p

theorem numbering_lt {n : Nat} (w : WeightedSupport n) (p q : ContourDart w) :
    contourNumbering w p < contourNumbering w q ↔ before (position w p) (position w q) := by
  let _ := contourOrder w
  change (monoEquivOfFin _ (contour_card w)).symm p < (monoEquivOfFin _ (contour_card w)).symm q ↔ _
  rw [OrderIso.lt_iff_lt]
  exact Prod.Lex.toLex_lt_toLex

def indexedEnds {n : Nat} (w : WeightedSupport n) (p : CopyOf w) : Dart n × Dart n :=
  (contourNumbering w (.inr (p,false)), contourNumbering w (.inr (p,true)))

theorem numbered_blue_noncrossing {n : Nat} (w : WeightedSupport n) (p q : CopyOf w) :
    ¬alternates (· < ·) (indexedEnds w p) (indexedEnds w q) := by
  simpa only [alternates, indexedEnds, numbering_lt, position] using all_expanded_noncrossing w p q

noncomputable def blueCopyEquiv {n : Nat} (w : WeightedSupport n) : (CopyOf w × Bool) ≃ geometricBlue w :=
  Equiv.ofBijective (fun p => ⟨contourNumbering w (.inr p), (blue_index w _).2 rfl⟩) (by
    constructor
    · intro p q h
      exact Sum.inr.inj ((contourNumbering w).injective (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      obtain ⟨q,rfl⟩ := (contourNumbering w).surjective z
      rcases q with r|p
      · have h := (blue_index w _).1 hz
        simp at h
      · exact ⟨p,rfl⟩)

theorem blue_card {n : Nat} (w : WeightedSupport n) : (toColoredPairing w).blue.card = 2*n := by
  have h := Fintype.card_congr (blueCopyEquiv w)
  simp only [Fintype.card_prod, Fintype.card_bool, copy_count, Fintype.card_coe] at h
  change (geometricBlue w).card = 2*n
  rw [← h, Nat.mul_comm]

end A006415.SixSlots
