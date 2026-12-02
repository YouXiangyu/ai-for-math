import GapExpansion
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex

namespace A006415.SixSlots

def readType (p : Event × Event) : Nat × Nat := (p.1.1/6,p.2.1/6)

theorem type_read {n : Nat} (w : WeightedSupport n) (p : CopyOf w) :
    readType (expandedPair w p) = (p.1.val.1.val,p.1.val.2.val) := by
  obtain ⟨e,i⟩ := p
  simp [readType, expandedPair, expand, block_source]

/-- Count copies after projecting actual pairs of endpoints back to their gaps. -/
theorem projected_multiplicity {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) :
    Nat.card {p : CopyOf w // readType (expandedPair w p) = (e.val.1.val,e.val.2.val)}
      = edgeMultiplicity w e := by
  have h (p : CopyOf w) :
      readType (expandedPair w p) = (e.val.1.val,e.val.2.val) ↔ p.1 = e := by
    rw [type_read]
    constructor
    · intro he
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
    · intro he
      rw [he]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans (Equiv.sigmaSubtype e))]
  simp

abbrev ContourDart {n : Nat} (w : WeightedSupport n) := Slot ⊕ (CopyOf w × Bool)

def position {n : Nat} (w : WeightedSupport n) : ContourDart w → Event
  | .inl r => (block r r, 0)
  | .inr (p, false) => (expandedPair w p).1
  | .inr (p, true) => (expandedPair w p).2

private theorem block_inj :
    ∀ a b c d : Slot, block a b = block c d → a = c ∧ b = d := by decide

theorem position_injective {n : Nat} (w : WeightedSupport n) : Function.Injective (position w) := by
  rintro (r|⟨⟨e,i⟩,t⟩) (s|⟨⟨f,j⟩,u⟩) h
  · exact congrArg Sum.inl (block_inj _ _ _ _ (congrArg Prod.fst h)).1
  · have hf := (occupied_rules _).1 _ f.prop
    have hfn := ne_of_lt hf
    cases u <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h) <;> grind
  · have he := (occupied_rules _).1 _ e.prop
    have hen := ne_of_lt he
    cases t <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h) <;> grind
  · have he := (occupied_rules _).1 _ e.prop
    have hen := ne_of_lt he
    have hf := (occupied_rules _).1 _ f.prop
    have hfn := ne_of_lt hf
    cases t <;> cases u <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h)
    · have hef : e = f := Subtype.ext (Prod.ext h₁ h₂)
      subst f
      have hij : i = j := Fin.ext (congrArg Prod.snd h)
      subst j
      rfl
    · rw [h₁,h₂] at he
      exact False.elim (lt_asymm hf he)
    · rw [h₁,h₂] at he
      exact False.elim (lt_asymm hf he)
    · have hef : e = f := Subtype.ext (Prod.ext h₂ h₁)
      subst f
      have heq := congrArg Prod.snd h
      dsimp at heq
      have hi := i.isLt
      have hj := j.isLt
      have hij : i = j := by apply Fin.ext; omega
      subst j
      rfl

theorem contour_card {n : Nat} (w : WeightedSupport n) :
    Fintype.card (ContourDart w) = 2*(n+3) := by
  rw [Fintype.card_sum, Fintype.card_prod, copy_count]
  simp [Slot]
  omega

@[instance_reducible] def contourOrder {n : Nat} (w : WeightedSupport n) : LinearOrder (ContourDart w) :=
  LinearOrder.lift' (fun d => toLex (position w d)) ((toLex.injective).comp (position_injective w))

/-- The canonical positions used by MapData, obtained by sorting all events. -/
def contourNumbering {n : Nat} (w : WeightedSupport n) : ContourDart w ≃ Dart n := by
  letI := contourOrder w
  exact (monoEquivOfFin _ (contour_card w)).symm.toEquiv

end A006415.SixSlots
