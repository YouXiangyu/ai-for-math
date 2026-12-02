import GeneratedGeometry
import Intervals

namespace A006415.SixSlots
open Equiv ChordProof Audit

theorem valid_of_crossing_connected {n : Nat} (w : WeightedSupport n)
    (H : ChordConnected (N:=2*(n+2)+1) (toColoredPairing w).partner) :
    (toColoredPairing w).decode.Valid := by
  let p := toColoredPairing w
  let a := p.partner
  let T := p.blue
  let b := partialPartner a T p.invol p.stable
  let r := finRotate (2*(n+3))*b
  have ai (z : Dart n) : a (a z)=z := congrArg (fun (t : Perm (Dart n)) => t z) p.invol
  have hb (z : Dart n) : b z = if z∈T then a z else z := rfl
  have hb₂ (z : Dart n) : b (b z)=z := by
    by_cases ht : z∈T
    · have hat : a z ∈ T := (p.stable z).mp ht
      simp [hb,ht,hat,ai]
    · simp [hb,ht]
  have hT : connected r a T := contour_tree_connected a b T ai p.stable hb
  have hU : connected r a Finset.univ := by
    intro x y
    refine Relation.ReflTransGen.mono (r := fun i j => r i=j ∨ i∈T ∧ a i=j) (p := fun i j => r i=j ∨ i∈(Finset.univ : Finset (Dart n)) ∧ a i=j) ?_ x y (hT x y)
    rintro i j (h|⟨_,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _,h⟩
  have hs := twice_smallEnds a T ai (expanded_partner_fixedpoint_free w) p.stable
  have hn : (smallEnds a T).card = n := by
    have hcard : T.card=2*n := blue_card w
    omega
  have hv := planar_blue_vertex_count a b T ai (expanded_partner_fixedpoint_free w)
    p.stable hb (generated_planar w)
  rw [hn] at hv
  have hsplit : SplitSafe r a := by
    apply (splitSafe_iff_chordConnected (N:=2*(n+2)+1) r a b (Equiv.refl _) a
      (fun _ => rfl) (fun z => by change finRotate _ (b (b z)) = finRotate _ z; rw [hb₂])
      hU hb₂ (fun z => by by_cases h : z∈T <;> simp [hb,h])).mpr
    exact H
  exact ⟨p.invol,expanded_partner_fixedpoint_free w,hv,faces_generated w,hU,hsplit,
    p.stable,blue_card w,hT⟩

end A006415.SixSlots
