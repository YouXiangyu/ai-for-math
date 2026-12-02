import GapJoined

namespace A006415.ChordProof
open A006415.SixSlots

private theorem sideTouch : ∀ r : reds.toFinset, ∀ b : Edge, b.1 < b.2 →
    boundary b = true → (∃ e : Edge, e∈r.val ∧ meets e b = true) ∧
    ∀ e f : Edge, e∈r.val → f∈r.val → meets e b = true → meets f b = true → e=f := by
  intro r b sorted side
  have inEdges : b ∈ edges := by
    rcases b with ⟨x,y⟩
    simp [edges,slots,sorted]
  have hAll := List.all_eq_true.mp red_geometry.2.2.2.1 r.val (List.mem_toFinset.mp r.property)
  have h := List.all_eq_true.mp hAll b (List.mem_filter.mpr ⟨inEdges,side⟩)
  simp only [beq_iff_eq] at h
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp h
  have mem (q : Edge) : (q∈r.val ∧ meets q b = true) ↔ q=e := by
    calc
      _ ↔ q ∈ r.val.filter (fun f => meets f b) := List.mem_filter.symm
      _ ↔ q=e := by rw [he]; simp
  exact ⟨⟨e,(mem e).2 rfl⟩, fun f g fm gm hf hg =>
    ((mem f).1 ⟨fm,hf⟩).trans ((mem g).1 ⟨gm,hg⟩).symm⟩

theorem joined_congr_set (r a b : List Edge) (h : a.toFinset = b.toFinset) :
    joined r a = true ↔ joined r b = true := by
  have eq (x : Edge) : x∈a ↔ x∈b := by rw [← List.mem_toFinset, h,List.mem_toFinset]
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,bne_iff_ne]
  simp_rw [eq]

/-- Polygon sides have one red neighbor each; removing them preserves and
reflects the exact finite census predicate, independent of the genus. -/
theorem joined_remove_boundary (r : reds.toFinset) (B : List Edge)
    (sorted : ∀ e∈B, e.1<e.2) :
    joined r.val (B.filter fun e => !boundary e) = true ↔ joined r.val B = true := by
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,bne_iff_ne,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨cover,connect⟩
    constructor
    · intro e em
      cases h : boundary e with
      | false => exact cover _ ⟨em,h⟩
      | true => exact (sideTouch r e (sorted _ em) h).1
    · intro e em
      obtain ⟨f,fm,ne,edge|⟨b,bm,t,u⟩⟩ := connect e em
      · exact ⟨f,fm,ne,.inl edge⟩
      · exact ⟨f,fm,ne,.inr ⟨b,bm.1,t,u⟩⟩
  · rintro ⟨cover,connect⟩
    constructor
    · intro e em; exact cover e em.1
    · intro e em
      obtain ⟨f,fm,ne,edge|⟨b,bm,t,u⟩⟩ := connect e em
      · exact ⟨f,fm,ne,.inl edge⟩
      · have diag : boundary b = false := by
          cases h : boundary b with
          | false => rfl
          | true => exact (ne ((sideTouch r b (sorted _ bm) h).2 e f em fm t u)).elim
        exact ⟨f,fm,ne,.inr ⟨b,⟨bm,diag⟩,t,u⟩⟩

#print axioms joined_remove_boundary
end A006415.ChordProof
