import GapGeometry

namespace A006415.ChordProof
variable {R B : Type*}
def ExpandedAdj (red : R → R → Prop) (touch : R → B → Prop) :
    R ⊕ B → R ⊕ B → Prop
  | .inl r,.inl s => red r s
  | .inl r,.inr b => touch r b
  | .inr b,.inl r => touch r b
  | .inr _,.inr _ => False

def Joined3 (red : R → R → Prop) (touch : R → B → Prop) : Prop :=
  (∀ b, ∃ r, touch r b) ∧
  ∀ r, ∃ s, r ≠ s ∧ (red r s ∨ ∃ b, touch r b ∧ touch s b)

theorem three_red_compression [Fintype R] (three : Fintype.card R=3)
    (red : R → R → Prop) (symm : ∀ {r s}, red r s → red s r) (touch : R → B → Prop) :
    (∀ x y, Relation.EqvGen (ExpandedAdj red touch) x y) ↔ Joined3 red touch := by
  classical
  have : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let A := Relation.EqvGen (ExpandedAdj red touch)
  let rr := fun r s => red r s ∨ ∃ b, touch r b ∧ touch s b
  have connect {r s : R} (h : rr r s) : A (.inl r) (.inl s) := by
    rcases h with e | ⟨b,p,q⟩
    · exact .rel _ _ e
    · have h₁ : A (.inl r) (.inr b) := .rel _ _ p
      have h₂ : A (.inr b) (.inl s) := .rel _ _ q
      exact .trans _ _ _ h₁ h₂
  constructor
  · intro all
    constructor
    · intro b
      by_contra! none
      let S := fun z : R ⊕ B => z = .inr b
      have hs (x y : R ⊕ B) (h : ExpandedAdj red touch x y) : S x ↔ S y := by
        cases x with
        | inl r =>
          cases y with
          | inl s => simp [S]
          | inr v =>
            simp only [S,Sum.inl_ne_inr,false_iff,Sum.inr.injEq]
            rintro rfl; exact none r h
        | inr v =>
          cases y with
          | inl r =>
            simp only [S,Sum.inl_ne_inr,iff_false,Sum.inr.injEq]
            rintro rfl; exact none r h
          | inr t => exact h.elim
      obtain ⟨r⟩ := (inferInstance : Nonempty R)
      have bad := (equivGen_closed hs (all (.inr b) (.inl r))).1 (show S (.inr b) from rfl)
      cases bad
    · intro r
      by_contra! lonely
      have lm (s : R) (h : rr r s) : s=r := by
        by_contra ne
        obtain ⟨deny,cannot⟩ := lonely s (Ne.symm ne)
        rcases h with h|⟨b,h₁,h₂⟩
        · exact deny h
        · exact cannot b h₁ h₂
      let side : R ⊕ B → Prop := Sum.elim (·=r) (touch r)
      have stable (x y : R ⊕ B) (h : ExpandedAdj red touch x y) : side x ↔ side y := by
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            change u=r ↔ v=r
            exact ⟨fun eq => lm v (.inl (eq ▸ h)),fun eq => lm u (.inl (eq ▸ symm h))⟩
          | inr b =>
            change u=r ↔ touch r b
            exact ⟨fun eq => eq ▸ h,fun a => lm u (.inr ⟨b,a,h⟩)⟩
        | inr b =>
          cases y with
          | inl v =>
            change touch r b ↔ v=r
            exact ⟨fun a => lm v (.inr ⟨b,a,h⟩),fun eq => eq ▸ h⟩
          | inr t => exact h.elim
      obtain ⟨s,ne⟩ := exists_ne r
      exact ne ((equivGen_closed stable (all (.inl r) (.inl s))).1 rfl)
  · rintro ⟨blue,redn⟩
    have total (r s : R) : A (.inl r) (.inl s) := by
      by_contra no
      obtain ⟨t,rt,ert⟩ := redn r
      obtain ⟨w,sw,esw⟩ := redn s
      have ct := connect ert
      have cw := connect esw
      have rs : r≠s := by rintro rfl; exact no (.refl _)
      have rw' : r≠w := by rintro rfl; exact no (.symm _ _ cw)
      have ts : t≠s := by rintro rfl; exact no ct
      have tw : t≠w := by rintro rfl; exact no (.trans _ _ _ ct (.symm _ _ cw))
      have four : ({r,t,s,w} : Finset R).card=4 := by simp [rt,rs,rw',ts,tw,sw]
      have bound := Finset.card_le_univ ({r,t,s,w} : Finset R)
      omega
    have attach (x : R⊕B) : ∃ r, A x (.inl r) := by
      cases x with
      | inl r => exact ⟨r,.refl _⟩
      | inr b => obtain ⟨r,h⟩ := blue b; exact ⟨r,.rel _ _ h⟩
    intro x y
    obtain ⟨r,xr⟩ := attach x
    obtain ⟨s,ys⟩ := attach y
    exact .trans _ _ _ xr (.trans _ _ _ (total r s) (.symm _ _ ys))

#print axioms three_red_compression
end A006415.ChordProof
