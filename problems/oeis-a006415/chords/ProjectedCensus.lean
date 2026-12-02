import RedProjection
import RedRepresentative

namespace A006415.ChordProof
open Equiv Equiv.Perm SixSlots

variable {n : ℕ}

private theorem bounded_minimum (p : Perm Slot) (i : Slot) :
    (∀ j < 6, i ≤ (p^j) i) ↔ ∀ j : ℕ, i ≤ (p^j) i := by
  constructor
  · intro H j
    have hc : p.SameCycle i ((p^j) i) := ⟨(j : ℤ),by simp⟩
    by_cases fixed : p i = i
    · exact le_of_eq (hc.eq_of_left fixed)
    · obtain ⟨k,hk,he⟩ := hc.exists_pow_eq_of_mem_support (mem_support.mpr fixed)
      have hcard := (p.cycleOf i).support.card_le_univ
      change (p.cycleOf i).support.card ≤ 6 at hcard
      exact he ▸ H k (hk.trans_le hcard)
  · exact fun H j _ => H j

theorem six_faces_count (p : Perm Slot) (r : List Edge) (hm : ∀ i, faceNext r i = p i) :
    SixSlots.faces r = (minima p).card := by
  classical
  let good (i : Slot) := (List.range 6).all fun j => decide (i ≤ (faceNext r)^[j] i)
  have hitt (j : ℕ) (i : Slot) : (faceNext r)^[j] i = (p^j) i := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, ih, hm, pow_succ, mul_apply]
  have hli (i : Slot) : good i = true ↔ ∀ j : ℕ, i ≤ (p^j) i := by
    simpa [good, hitt] using bounded_minimum p i
  change (slots.filter good).length = _
  unfold slots
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter good)]
  congr 1
  ext i
  simp [minima, hli]

/-- Choose the unique matching of red slots in the census with the induced partners. -/
noncomputable def redList (p : PositionedPairing n) : reds.toFinset :=
  Classical.choose ((representative_of_mate (redMate p) (redMate_involutive p) (redMate_ne p)).exists)

theorem redList_mate (p : PositionedPairing n) (i : Slot) :
    pairMate (redList p).val i = redMate p i :=
  Classical.choose_spec ((representative_of_mate (redMate p) (redMate_involutive p) (redMate_ne p)).exists) i

theorem faces_of_mate (p : PositionedPairing n) (r : List Edge) (agree : ∀ i, redMate p i = pairMate r i) :
    cycles (p.val.decode.rotation * p.val.partner) = SixSlots.faces r := by
  rw [face_card_project]
  apply (six_faces_count (reducedFace p) r ?_).symm
  intro i
  change pairMate r i + 1 = finRotate 6 (redMate p i)
  rw [agree,finRotate_apply]

theorem original_faces_eq_census (p : PositionedPairing n) :
    cycles (p.val.decode.rotation * p.val.partner) = SixSlots.faces (redList p).val :=
  faces_of_mate p _ (fun i => (redList_mate p i).symm)

theorem redList_toroidal (d : RedDiagrams n) : (redList d.positioned).val ∈ torusReds := by
  have h : SixSlots.faces (redList d.positioned).val = 2 :=
    (original_faces_eq_census d.positioned).symm.trans d.property.1.2.2.2.1
  exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (redList d.positioned).property,by simp [h]⟩

#print axioms original_faces_eq_census
#print axioms redList_toroidal
end A006415.ChordProof
