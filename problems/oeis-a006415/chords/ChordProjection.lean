import GapGeometry

namespace A006415.ChordProof
open Equiv A006415.Audit
variable {N : ℕ}
theorem eqvGen_lift {α β : Type*} {E : α → α → Prop} {F : β → β → Prop}
    (f : α → β) (edge : ∀ x y, E x y → Relation.EqvGen F (f x) (f y))
    {x y : α} (path : Relation.EqvGen E x y) : Relation.EqvGen F (f x) (f y) := by
  induction path with
  | rel x y h => exact edge x y h
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ ih
  | trans x y z h k ih ij => exact .trans _ _ _ ih ij

private theorem cross_flip {a : Perm (Point N)} (inv : ∀ x, a (a x)=x) (p q : Point N) :
    Cross a (a p) q ↔ Cross a p q := by
  unfold Cross
  rw [inv]
  exact ⟨alternates_swap_left,alternates_swap_left⟩

private theorem cross_flip_right {a : Perm (Point N)} (inv : ∀ x, a (a x)=x) (p q : Point N) :
    Cross a p (a q) ↔ Cross a p q := by
  exact ⟨fun h => let l := (cross_flip inv q p).1 ⟨h.2,h.1⟩; ⟨l.2,l.1⟩,
         fun h => let l := (cross_flip inv q p).2 ⟨h.2,h.1⟩; ⟨l.2,l.1⟩⟩

/-- Selecting the smaller endpoint of every chord preserves and reflects all
paths, with the original partner bonds contracted to single vertices. -/
theorem projection_connected {V : Type*} (a : Perm (Point N)) (inv : ∀ x, a (a x)=x)
    (p : V → Point N) (inj : Function.Injective p) (small : ∀ v, p v < a (p v))
    (cover : ∀ x, ∃ v, x=p v ∨ x=a (p v)) (E : V → V → Prop)
    (edges : ∀ v w, Cross a (p v) (p w) ↔ E v w) :
    ChordConnected a ↔ ∀ v w, Relation.EqvGen E v w := by
  classical
  choose f hf using cover
  have canonical (x : Point N) : p (f x) = min x (a x) := by
    rcases hf x with h|h
    · conv_rhs => rw [h,min_eq_left (small _).le]
    · conv_rhs => rw [h,inv,min_eq_right (small _).le]
  have fp (v : V) : f (p v)=v := inj (by rw [canonical,min_eq_left (small _).le])
  have fa (x : Point N) : f (a x)=f x := inj (by rw [canonical,canonical,inv,min_comm])
  have crossOr (v w : V) (x y : Point N) (hx : x=p v ∨ x=a (p v))
      (hy : y=p w ∨ y=a (p w)) (h : Cross a x y) : E v w := by
    apply (edges v w).1
    rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂ <;> subst x <;> subst y <;>
      simpa only [cross_flip inv,cross_flip_right inv] using h
  constructor
  · intro h v w
    have push (x y : Point N) (edge : Bond a x y) : Relation.EqvGen E (f x) (f y) := by
      rcases edge with e|e
      · subst y; rw [fa]; exact .refl _
      · exact .rel _ _ (crossOr _ _ _ _ (hf x) (hf y) e)
    simpa only [fp] using eqvGen_lift f push (h (p v) (p w))
  · intro h x y
    let A := Relation.EqvGen (Bond a)
    have pull (v w : V) (edge : E v w) : A (p v) (p w) :=
      .rel _ _ (.inr ((edges v w).2 edge))
    have start (z : Point N) : A z (p (f z)) := by
      rcases hf z with eq|eq
      · rw [eq]; rw [fp]; exact .refl _
      · exact .symm _ _ (.rel _ _ (.inl eq.symm))
    exact .trans _ _ _ (start x) (.trans _ _ _ (eqvGen_lift p pull (h _ _)) (.symm _ _ (start y)))

#print axioms projection_connected
end A006415.ChordProof
