import BuildPairing
import RedRepresentative

namespace A006415.SixSlots

def weightAt {n : Nat} (w : WeightedSupport n) (e : Edge) : Nat :=
  if h : e ∈ occupied w.2.1 then edgeMultiplicity w ⟨e,h⟩ else 0

theorem weightAt_pos {n : Nat} (w : WeightedSupport n) (e : Edge) :
    0 < weightAt w e ↔ e ∈ occupied w.2.1 := by
  by_cases h : e ∈ occupied w.2.1
  · simp [weightAt, h, edgeMultiplicity_pos]
  · simp [weightAt, h]

private theorem diag_mem {j : Nat} {d : List Edge × List Edge} (h : d ∈ diagonalEntries j) :
    d.1 ∈ reds ∧ d.2 ∈ supports diagonals ∧ d.2.length = j := by
  simp only [diagonalEntries, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r,hr,b,⟨hb,hl,_⟩,rfl⟩ := h
  exact ⟨(List.mem_filter.mp hr).1,hb,hl⟩

private theorem shape_decode {k : Fin 10} (s : Shape k) :
    (occupied s \ hexSides = s.2.1.val.2.toFinset) ∧
    (occupied s ∩ hexSides = s.2.2.val) := by
  obtain ⟨j,d,b⟩ := s
  have hb := (Finset.mem_powersetCard.mp b.prop).1
  have hdiag : ∀ e ∈ d.val.2.toFinset, e ∉ hexSides := by
    have h := (diag_mem d.prop).2.1
    have hs : ∀ b ∈ supports diagonals, ∀ e ∈ b, e ∉ hexSides := by decide
    simpa only [List.mem_toFinset] using hs _ h
  constructor <;> ext e <;> simp only [occupied, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] <;> grind

theorem shape_ext {k : Fin 10} (s t : Shape k)
    (hr : s.2.1.val.1 = t.2.1.val.1) (he : occupied s = occupied t) : s = t := by
  have hd : s.2.1.val.2.toFinset = t.2.1.val.2.toFinset := by rw [← (shape_decode s).1, he, (shape_decode t).1]
  have hb : s.2.2.val = t.2.2.val := by rw [← (shape_decode s).2, he, (shape_decode t).2]
  have hlist := List.inj_on_of_nodup_map duplicate_free.2 (diag_mem s.2.1.prop).2.1
    (diag_mem t.2.1.prop).2.1 hd
  obtain ⟨i,d,b⟩ := s
  obtain ⟨j,f,c⟩ := t
  have hij : i=j := Fin.ext ((diag_mem d.prop).2.2.symm.trans ((congrArg List.length hlist).trans (diag_mem f.prop).2.2))
  subst j
  have hdf : d = f := Subtype.ext (Prod.ext hr hlist)
  have hbc : b = c := Subtype.ext hb
  subst f; subst c; rfl

private theorem copies_ext {n k : Nat} (v w : Copies n k)
    (h : ∀ i, multiplicity v i = multiplicity w i) : v=w := by
  have hs : (extras v).toMultiset = (extras w).toMultiset := by
    apply Multiset.ext.mpr
    intro i
    exact Nat.add_left_cancel (h i)
  have he : extras v = extras w := Subtype.ext hs
  by_cases hk : k ≤ n
  · simpa [extras, Copies, hk] using he
  · have e : Empty := by simpa [Copies,hk] using v
    exact e.elim

/-- A weight is completely determined by its red pairing and the function
    recording the number of blue copies between each pair of labelled gaps. -/
theorem weighted_ext {n : Nat} (u v : WeightedSupport n)
    (hr : redPattern u = redPattern v) (hw : weightAt u = weightAt v) : u = v := by
  have ho : occupied u.2.1 = occupied v.2.1 := by
    ext e
    rw [← weightAt_pos, ← weightAt_pos, hw]
  have hk : u.1 = v.1 := Fin.ext ((occupied_card u.2.1).symm.trans
    ((congrArg Finset.card ho).trans (occupied_card v.2.1)))
  obtain ⟨k,s,w⟩ := u
  obtain ⟨l,t,z⟩ := v
  dsimp at hk
  subst l
  have hst : s=t := shape_ext s t hr ho
  subst t
  have h : w = z := by
    apply copies_ext
    intro i
    let e := indexOccupied s i
    have hz := congrFun hw e.val
    simpa [weightAt, e.prop, edgeMultiplicity, e] using hz
  subst z
  rfl

end A006415.SixSlots
