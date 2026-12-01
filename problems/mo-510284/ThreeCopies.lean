import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! A necessary condition for the containment-minimal rectangles in MO 510284.
We allow any cover with the prescribed bounding spans; disjointness and
connectedness of each copy are not needed for this obstruction. -/
namespace RectangleFrontier

abbrev Cell := ℤ × ℤ
abbrev Size := ℕ × ℕ

def inside (r : Size) (z : Cell) : Prop :=
  0 ≤ z.1 ∧ z.1 < (r.1 : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (r.2 : ℤ)

def extent (s : Set Cell) (coord : Cell → ℤ) (d : ℕ) : Prop :=
  ∃ lo : ℤ, (∀ z ∈ s, lo ≤ coord z ∧ coord z < lo + d) ∧
    (∃ z ∈ s, coord z = lo) ∧ (∃ z ∈ s, coord z + 1 = lo + d)

def hasSide (r : Size) (d : ℕ) : Prop := r.1 = d ∨ r.2 = d

def smallCover (u v : ℕ) (r : Size) : Prop :=
  ∃ k : ℕ, k ≤ 3 ∧ ∃ pieces : Fin k → Set Cell,
    (∀ z, inside r z ↔ ∃ i, z ∈ pieces i) ∧
    ∀ i, (extent (pieces i) Prod.fst u ∧ extent (pieces i) Prod.snd v) ∨
           (extent (pieces i) Prod.fst v ∧ extent (pieces i) Prod.snd u)

private def endCell (d : ℕ) (flag : Bool) : ℤ := if flag then (d : ℤ) - 1 else 0

private theorem fillsWidth {s : Set Cell} {coord : Cell → ℤ} {d n : ℕ}
    (h : extent s coord d) (bound : ∀ z ∈ s, 0 ≤ coord z ∧ coord z < (n : ℤ))
    {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) {i j : Bool} (hne : i ≠ j)
    (ea : coord a = endCell n i) (eb : coord b = endCell n j) : n = d := by
  obtain ⟨lo, range, ⟨x,hx,ex⟩, ⟨y,hy,ey⟩⟩ := h
  have ha' := range a ha
  have hb' := range b hb
  have hx' := bound x hx
  have hy' := bound y hy
  have lower : 0 ≤ lo := by omega
  have upper : lo + (d : ℤ) ≤ n := by omega
  cases i <;> cases j <;> simp [endCell] at ea eb hne <;> omega

theorem corner_obstruction {u v : ℕ} {r : Size} (hw : 0 < r.1) (hh : 0 < r.2)
    (h : smallCover u v r) : hasSide r u ∨ hasSide r v := by
  classical
  obtain ⟨k,hk,pieces,cover,boxes⟩ := h
  let corner (b : Bool × Bool) : Cell := (endCell r.1 b.1, endCell r.2 b.2)
  have mem (b : Bool × Bool) : ∃ i, corner b ∈ pieces i := by
    apply (cover (corner b)).mp
    rcases b with ⟨i,j⟩
    cases i <;> cases j <;> simp [corner, endCell, inside] <;> omega
  let f (b : Bool × Bool) := Classical.choose (mem b)
  have belongs (b : Bool × Bool) : corner b ∈ pieces (f b) := Classical.choose_spec (mem b)
  have notInj : ¬ Function.Injective f := by
    intro hf
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
    omega
  simp only [Function.Injective, not_forall] at notInj
  obtain ⟨a,b,eq,ne⟩ := notInj
  have ha := belongs a
  have hb := belongs b
  rw [← eq] at hb
  have xb (z : Cell) (hz : z ∈ pieces (f a)) :
      0 ≤ z.1 ∧ z.1 < (r.1 : ℤ) := by
    have h := (cover z).mpr ⟨f a,hz⟩
    exact ⟨h.1,h.2.1⟩
  have yb (z : Cell) (hz : z ∈ pieces (f a)) :
      0 ≤ z.2 ∧ z.2 < (r.2 : ℤ) := ((cover z).mpr ⟨f a,hz⟩).2.2
  by_cases hx : a.1 = b.1
  · have hy : a.2 ≠ b.2 := fun e => ne (Prod.ext hx e)
    rcases boxes (f a) with ⟨_,ey⟩ | ⟨_,ey⟩
    · exact Or.inr (Or.inr (fillsWidth ey yb ha hb hy rfl rfl))
    · exact Or.inl (Or.inr (fillsWidth ey yb ha hb hy rfl rfl))
  · rcases boxes (f a) with ⟨ex,_⟩ | ⟨ex,_⟩
    · exact Or.inl (Or.inl (fillsWidth ex xb ha hb hx rfl rfl))
    · exact Or.inr (Or.inl (fillsWidth ex xb ha hb hx rfl rfl))

private theorem shared_side_comparable {r s : Size} {d : ℕ}
    (hr : r.1 ≤ r.2) (hs : s.1 ≤ s.2) (a : hasSide r d) (b : hasSide s d) :
    (r.1 ≤ s.1 ∧ r.2 ≤ s.2) ∨ (s.1 ≤ r.1 ∧ s.2 ≤ r.2) := by
  rcases a with h | h <;> rcases b with h' | h' <;> omega

theorem at_most_two {u v : ℕ} {F : Finset Size}
    (proper : ∀ r ∈ F, 0 < r.1 ∧ r.1 ≤ r.2)
    (antichain : ∀ r ∈ F, ∀ s ∈ F, r.1 ≤ s.1 → r.2 ≤ s.2 → r = s)
    (small : ∀ r ∈ F, smallCover u v r) : F.card ≤ 2 := by
  classical
  let f (r : {x // x ∈ F}) : Bool := decide (hasSide r.val u)
  have hits (r : {x // x ∈ F}) : hasSide r.val u ∨ hasSide r.val v := by
    obtain ⟨h1,h2⟩ := proper r.val r.property
    exact corner_obstruction h1 (lt_of_lt_of_le h1 h2) (small r.val r.property)
  have inj : Function.Injective f := by
    intro r s he
    have equiv : hasSide r.val u ↔ hasSide s.val u := by
      simpa [f] using he
    have common : ∃ d, hasSide r.val d ∧ hasSide s.val d := by
      by_cases h : hasSide r.val u
      · exact ⟨u,h,equiv.mp h⟩
      · exact ⟨v,(hits r).resolve_left h,(hits s).resolve_left (fun hs => h (equiv.mpr hs))⟩
    obtain ⟨d,hr,hs⟩ := common
    apply Subtype.ext
    rcases shared_side_comparable (proper r.val r.property).2 (proper s.val s.property).2 hr hs with lr | rl
    · exact antichain _ r.property _ s.property lr.1 lr.2
    · exact (antichain _ s.property _ r.property rl.1 rl.2).symm
  simpa using Fintype.card_le_of_injective f inj

end RectangleFrontier

#print axioms RectangleFrontier.at_most_two
