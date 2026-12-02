import SideRemoval

namespace A006415.ChordProof
open Equiv A006415.Audit A006415.SixSlots
variable {n : ℕ}

theorem diagram_geometry (d : RedDiagrams n) :
    BluePlanar d.val.partner d.val.blue ∧ ChordConnected (N:=2*(n+2)+1) d.val.partner := by
  let b := partialPartner d.val.partner d.val.blue d.val.invol d.val.stable
  let r := d.val.decode.rotation
  have hblue (z : Dart n) : b z=if z∈d.val.blue then d.val.partner z else z := rfl
  have inv (z : Dart n) : d.val.partner (d.val.partner z)=z :=
    congrArg (fun (p : Perm (Dart n)) => p z) d.val.invol
  have bi (z : Dart n) : b (b z)=z := by
    by_cases hz : z ∈ d.val.blue
    · simp [hblue,hz,(d.val.stable z).1 hz,inv]
    · simp [hblue,hz]
  have turn (z : Dart n) : (r*b) z = finRotate _ z := by
    change finRotate _ (b (b z)) = _
    rw [bi]
  have col (z : Dart n) : b z=z ∨ b z=d.val.partner z := by
    by_cases hz : z∈d.val.blue <;> simp [hblue,hz]
  have plan := valid_blue_planar d.val.decode d.property.1 (1 : Perm (Dart n)) turn
  have conn := (splitSafe_iff_chordConnected r d.val.partner b (Equiv.refl _)
      d.val.partner (fun _ => rfl) turn d.property.1.2.2.2.2.1 bi col).1 d.property.1.2.2.2.2.2.1
  exact ⟨by simpa [ColoredPairing.decode] using plan,conn⟩

theorem diagram_support_admissible (d : RedDiagrams n) :
    (∀e∈blueSupport d.positioned, e.1<e.2) ∧
    (∀e∈blueSupport d.positioned, ∀f∈blueSupport d.positioned,cross e f=false) ∧
    joined (redList d.positioned).val (blueSupport d.positioned).toList = true := by
  obtain ⟨plan,conn⟩ := diagram_geometry d
  exact ⟨support_strict _ plan conn,
    fun _ he _ hf => support_noninterleaving _ plan he hf,
    (joined_iff_chordConnected _ plan _ (by simp)).2 conn⟩

#print axioms diagram_geometry
#print axioms diagram_support_admissible
end A006415.ChordProof
