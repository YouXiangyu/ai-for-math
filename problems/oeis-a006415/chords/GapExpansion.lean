import Enumerators

namespace A006415.SixSlots

/-- First coordinate locates a gap and destination block, second locates a copy. -/
abbrev Event := Nat × Nat

def before (a b : Event) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

def alternates {α : Type} (lt : α → α → Prop) (e f : α × α) : Prop :=
  (lt e.1 f.1 ∧ lt f.1 e.2 ∧ lt e.2 f.2) ∨
  (lt f.1 e.1 ∧ lt e.1 f.2 ∧ lt f.2 e.2)

/-- Gaps are clockwise; among destinations the reverse clockwise order comes first. -/
def block (a b : Slot) : Nat := 6*a.val + ((a.val+6-b.val)%6)
def blocks (e : Edge) : Nat × Nat := (block e.1 e.2, block e.2 e.1)

def expand (e : Edge) (m : Nat) (i : Fin m) : Event × Event :=
  ((block e.1 e.2,i.val), (block e.2 e.1,m-1-i.val))

theorem block_source : ∀ a b : Slot, block a b / 6 = a.val := by decide
theorem block_order : ∀ e : Edge, e.1 < e.2 → (blocks e).1 < (blocks e).2 := by decide

private theorem block_geometry : ∀ e f : Edge, e.1 < e.2 → f.1 < f.2 → e ≠ f →
    (blocks e).1 ≠ (blocks f).1 ∧ (blocks e).1 ≠ (blocks f).2 ∧
    (blocks e).2 ≠ (blocks f).1 ∧ (blocks e).2 ≠ (blocks f).2 ∧
    ((( (blocks e).1 < (blocks f).1 ∧ (blocks f).1 < (blocks e).2 ∧ (blocks e).2 < (blocks f).2) ∨
     ( (blocks f).1 < (blocks e).1 ∧ (blocks e).1 < (blocks f).2 ∧ (blocks f).2 < (blocks e).2))
        ↔ (cross e f = true)) := by decide

/-- Distinct blue types cross after expansion exactly when their hexagon edges cross. -/
theorem expanded_cross_iff (e f : Edge) (he : e.1 < e.2) (hf : f.1 < f.2)
    (hne : e ≠ f) {m n : Nat} (i : Fin m) (j : Fin n) :
    alternates before (expand e m i) (expand f n j) ↔ cross e f = true := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := block_geometry e f he hf hne
  unfold blocks at h₁ h₂ h₃ h₄ h₅
  simp only [alternates, before, expand, h₁, h₂, h₄, Ne.symm h₁,
    Ne.symm h₃, Ne.symm h₄, false_and, or_false]
  exact h₅

/-- Copies of one type are paired in reverse order at their second gap. -/
theorem expanded_parallel (e : Edge) (he : e.1 < e.2) (m : Nat) (i j : Fin m) :
    ¬alternates before (expand e m i) (expand e m j) := by
  have h : block e.1 e.2 < block e.2 e.1 := block_order e he
  have hi := i.isLt
  have hj := j.isLt
  simp only [alternates, before, expand]
  omega

/-- Projecting the two generated events returns exactly their geometric type and index. -/
theorem compress_expand (e : Edge) (m : Nat) (i : Fin m) :
    (((expand e m i).1.1 / 6, (expand e m i).2.1 / 6), (expand e m i).1.2) =
    ((e.1.val, e.2.val), i.val) := by simp [expand, block_source]

/-- Rotating the starting gap to the origin puts both local endpoints before
    both outside partners.  If the outside partners occur in this order,
    noncrossing forces the two local endpoints to occur in the reverse order. -/
theorem local_order_forced {a b c d : Nat} (hab : a ≠ b)
    (had : a < d) (hbc : b < c) (hcd : c < d)
    (nc : ¬ alternates (· < ·) (a,c) (b,d)) : b < a := by
  simp only [alternates] at nc
  omega

/-- Two groups in the same two gaps necessarily pair in reverse order. -/
theorem parallel_order_forced {a b c d : Nat} (hab : a < b)
    (hbc : b < c) (hbd : b < d) (hcd : c ≠ d)
    (nc : ¬ alternates (· < ·) (a,c) (b,d)) : d < c := by
  simp only [alternates] at nc
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem diagonal_rules : ∀ j : Fin 10, ∀ d : diagonalEntries j,
    ∀ e : d.val.2.toFinset, e.val.1 < e.val.2 ∧
      ∀ f : d.val.2.toFinset, cross e f = false := by decide

private theorem side_rules : ∀ e : hexSides,
    e.val.1 < e.val.2 ∧ ∀ f : Edge, f.1 < f.2 →
      cross e f = false ∧ cross f e = false := by decide

theorem occupied_rules {k : Fin 10} (s : Shape k) :
    (∀ e ∈ occupied s, e.1 < e.2) ∧
    (∀ e ∈ occupied s, ∀ f ∈ occupied s, cross e f = false) := by
  obtain ⟨j,d,b⟩ := s
  have hj : j.val < 10 := by have := j.isLt; have := k.isLt; omega
  have h := diagonal_rules ⟨j.val,hj⟩ d
  have hs := (Finset.mem_powersetCard.mp b.prop).1
  have ordered (e : Edge) (he : e ∈ d.val.2.toFinset ∪ b.val) : e.1 < e.2 := by
    rcases Finset.mem_union.mp he with he | he
    · exact (h ⟨e,he⟩).1
    · exact (side_rules ⟨e,hs he⟩).1
  refine ⟨ordered,?_⟩
  intro e he f hf
  have oe := ordered e he
  have of_ := ordered f hf
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp hf with hf | hf
    · exact (h ⟨e,he⟩).2 ⟨f,hf⟩
    · exact ((side_rules ⟨f,hs hf⟩).2 e oe).2
  · exact ((side_rules ⟨e,hs he⟩).2 f of_).1

abbrev CopyOf {n : Nat} (w : WeightedSupport n) :=
  (e : occupied w.2.1) × Fin (edgeMultiplicity w e)

def expandedPair {n : Nat} (w : WeightedSupport n) (p : CopyOf w) : Event × Event :=
  expand p.1.val (edgeMultiplicity w p.1) p.2

theorem all_expanded_noncrossing {n : Nat} (w : WeightedSupport n) (p q : CopyOf w) :
    ¬ alternates before (expandedPair w p) (expandedPair w q) := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  obtain ⟨ho, hn⟩ := occupied_rules w.2.1
  by_cases h : e = f
  · subst f
    exact expanded_parallel e.val (ho _ e.prop) _ i j
  · have hv : e.val ≠ f.val := fun he => h (Subtype.ext he)
    intro hc
    have hcross := (expanded_cross_iff _ _ (ho _ e.prop) (ho _ f.prop) hv i j).mp hc
    simp [hn _ e.prop _ f.prop] at hcross

theorem copy_count {n : Nat} (w : WeightedSupport n) : Fintype.card (CopyOf w) = n := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using edgeMultiplicity_total w

end A006415.SixSlots
