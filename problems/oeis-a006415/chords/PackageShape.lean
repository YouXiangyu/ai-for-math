import GeometricTypes
import Enumerators

namespace A006415.SixSlots

private theorem edges_complete :
    ∀ e : Edge, e.1 < e.2 → e ∉ hexSides → e ∈ diagonals := by decide
private theorem diag_nodup : ∀ l ∈ supports diagonals, l.Nodup := by decide

/-- Recover an actual Shape from an admissible red template, actual polygon
    edges, and the compressed connectivity condition on its diagonal part. -/
theorem shape_of_diagonal (r : List Edge) (R : Finset Edge)
    (rt : r ∈ torusReds) (ord : ∀ e ∈ R, e.1 < e.2)
    (nc : ∀ e ∈ R, ∀ f ∈ R, cross e f = false)
    (connect : ∀ l : List Edge, l.toFinset = R \ hexSides → joined r l = true) :
    ∃ (k : Fin 10) (s : Shape k), occupied s = R ∧ s.2.1.val.1 = r := by
  classical
  let D := R \ hexSides
  let S := R ∩ hexSides
  have hdR : D ⊆ R := Finset.sdiff_subset
  have hsH : S ⊆ hexSides := Finset.inter_subset_right
  have hun : D ∪ S = R := by ext e; simp [D,S]; tauto
  have hdis : Disjoint D S := by
    rw [Finset.disjoint_left]
    intro e he ht
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp ht).2
  have hcard : D.card + S.card = R.card := by rw [← Finset.card_union_of_disjoint hdis,hun]
  have hh : D ∈ ((supports diagonals).map List.toFinset).toFinset := by
    rw [diagonal_supports_complete,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro e he
      exact List.mem_toFinset.mpr (edges_complete e (ord e (hdR he)) (Finset.mem_sdiff.mp he).2)
    · exact fun e he f hf => nc e (hdR he) f (hdR hf)
  obtain ⟨l,hl,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  have hlen : l.length = D.card := by
    rw [← he,List.toFinset_card_of_nodup (diag_nodup _ hl)]
  have hlen3 : l.length ≤ 3 := by
    exact of_decide_eq_true ((List.all_eq_true.mp diagonal_length_bound) l hl)
  have hs6 : S.card ≤ 6 := by
    have temp := Finset.card_le_card hsH
    rwa [show hexSides.card = 6 by decide] at temp
  have hk : R.card < 10 := by omega
  let k : Fin 10 := ⟨R.card,hk⟩
  let j : Fin (k.val+1) := ⟨l.length,by dsimp [k]; omega⟩
  have hd : (r,l) ∈ diagonalEntries j.val := by
    simp only [diagonalEntries,List.mem_toFinset,List.mem_flatMap,List.mem_map,
      List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    exact ⟨r,rt,l,⟨hl,rfl,connect l he⟩,rfl⟩
  have hs : S ∈ hexSides.powersetCard (k.val-j.val) := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨hsH,by dsimp [k,j]; omega⟩
  let s : Shape k := ⟨j,⟨(r,l),hd⟩,⟨S,hs⟩⟩
  refine ⟨k,s,?_,rfl⟩
  change l.toFinset ∪ S = R
  rw [he,hun]

end A006415.SixSlots
