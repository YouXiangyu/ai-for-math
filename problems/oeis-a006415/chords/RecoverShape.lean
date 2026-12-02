import PackageShape
import SideRemoval

namespace A006415.SixSlots
open ChordProof

private theorem side_iff : ∀ e : Edge, e.1 < e.2 → (e∈hexSides ↔ boundary e = true) := by decide

/-- Every edge-set configuration accepted by the geometric predicates really
    is one of the finite Shapes, with its given red pairing and support. -/
theorem shape_of_admissible (r : List Edge) (R : Finset Edge)
    (rt : r ∈ torusReds) (ord : ∀ e ∈ R, e.1 < e.2)
    (nc : ∀ e ∈ R, ∀ f ∈ R, cross e f = false)
    (con : joined r R.toList = true) :
    ∃ (k : Fin 10) (s : Shape k), occupied s = R ∧ s.2.1.val.1 = r := by
  apply shape_of_diagonal r R rt ord nc
  intro l hl
  let red : reds.toFinset := ⟨r,List.mem_toFinset.mpr (List.mem_filter.mp rt).1⟩
  have hsort : ∀ e∈R.toList, e.1<e.2 := fun e he => ord e (Finset.mem_toList.mp he)
  have hjoin := (joined_remove_boundary red R.toList hsort).mpr con
  apply (joined_congr_set r l (R.toList.filter fun e => !boundary e) ?_).mpr hjoin
  rw [hl]
  ext e
  simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_filter,Finset.mem_toList,
    Bool.not_eq_true']
  by_cases he : e∈R
  · simp [he,side_iff e (ord e he)]
  · simp [he]

#print axioms shape_of_admissible

end A006415.SixSlots
