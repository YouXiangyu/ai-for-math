import Audit
import Mathlib.Logic.Equiv.Fin.Rotate

namespace A006415.Audit

open Equiv
variable {N : ℕ}
abbrev Point (N : ℕ) := Fin (N+1)

def Between (p q z : ℕ) : Prop := (p < z ∧ z < q) ∨ (q < z ∧ z < p)

def Alternates (p q x y : ℕ) : Prop :=
  (Between p q x ↔ ¬ Between p q y) ∧ (Between x y p ↔ ¬ Between x y q)

def Cross (a : Perm (Point N)) (x y : Point N) : Prop :=
  Alternates x.val (a x).val y.val (a y).val

def Bond (a : Perm (Point N)) (x y : Point N) : Prop := a x = y ∨ Cross a x y

def ChordConnected (a : Perm (Point N)) : Prop := ∀ x y, Relation.EqvGen (Bond a) x y

def OrderConvex (S : Point N → Prop) : Prop :=
  ∀ x y z, S x → S z → x ≤ y → y ≤ z → S y

private theorem cross_of_disagreement {p q x y : ℕ}
    (hx : x ≠ p) (hx' : x ≠ q) (hy : y ≠ p) (hy' : y ≠ q)
    (hd : ¬(Between p q x ↔ Between p q y)) : Alternates p q x y := by
  unfold Alternates Between at *
  omega

private theorem same_side_of_cross {p q x x' y y' : ℕ}
    (hx : Between p q x ↔ Between p q x')
    (hy : Between p q y ↔ Between p q y')
    (hc : Alternates x x' y y') : Between p q x ↔ Between p q y := by
  unfold Alternates Between at *
  omega

private theorem equivGen_invariant {α : Type*} {E : α → α → Prop}
    {P : α → Prop} (he : ∀ x y, E x y → (P x ↔ P y)) {x y : α}
    (h : Relation.EqvGen E x y) : P x ↔ P y := by
  induction h with
  | rel x y h => exact he x y h
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- Disconnection is equivalent to the existence of a nonempty proper ordinary
interval closed under the matching. The interval can be chosen to omit dart zero. -/
theorem chordConnected_iff {a : Perm (Point N)} :
    ChordConnected a ↔ ¬ ∃ S : Point N → Prop,
      (∃ x, S x) ∧ ¬ S 0 ∧ Closed a S ∧ OrderConvex S := by
  classical
  constructor
  · rintro h ⟨S,⟨x,hx⟩,hy,ha,cv⟩
    have forb (p q : Point N) (hp : S p) (hq : ¬S q) : ¬Cross a p q := by
      intro hc
      have no (t : Point N) (ht : ¬ S t) : ¬ Between p.val (a p).val t.val := by
        rintro (⟨hpt,hta⟩|⟨hat,htp⟩)
        · exact ht (cv p t (a p) hp ((ha p).2 hp) hpt.le hta.le)
        · exact ht (cv (a p) t p ((ha p).2 hp) hp hat.le htp.le)
      exact ((hc.1).2 (no (a q) (fun h => hq ((ha q).1 h)))) |> no q hq
    have hedge (p q : Point N) (e : Bond a p q) : S p ↔ S q := by
      rcases e with h | hc
      · subst q; exact (ha p).symm
      · by_cases hp : S p <;> by_cases hq : S q
        · exact iff_of_true hp hq
        · exact (forb p q hp hq hc).elim
        · exact (forb q p hq hp ⟨hc.2,hc.1⟩).elim
        · exact iff_of_false hp hq
    exact hy ((equivGen_invariant hedge (h x 0)).1 hx)
  · intro hnot
    by_contra disconnected
    let C : Point N → Prop := fun z => Relation.EqvGen (Bond a) 0 z
    have c0 : C 0 := .refl _
    have ce {p q : Point N} (h : Bond a p q) : C p ↔ C q := by
      have eg := Relation.EqvGen.rel p q h
      exact ⟨fun u => .trans _ _ _ u eg, fun u => .trans _ _ _ u (.symm _ _ eg)⟩
    have cp (p : Point N) : C p ↔ C (a p) := ce (.inl rfl)
    obtain ⟨w,hw⟩ : ∃ w, ¬ C w := by
      by_contra! hall
      exact disconnected (fun x y => .trans _ _ _ (.symm _ _ (hall x)) (hall y))
    have cavity (z : Point N) (hz : ¬C z) (e : Point N) (he : C e) :
        ¬ Between z.val (a z).val e.val := by
      let I : Point N → Prop := fun t => Between z.val (a z).val t.val
      have noend (t : Point N) (ht : C t) : t.val ≠ z.val ∧ t.val ≠ (a z).val := by
        constructor
        · intro heq; exact hz (Fin.ext heq ▸ ht)
        · intro heq; exact hz ((cp z).2 (Fin.ext heq ▸ ht))
      have side (t : Point N) (ht : C t) : I t ↔ I (a t) := by
        by_contra h
        have alt := cross_of_disagreement (noend t ht).1 (noend t ht).2
            (noend (a t) ((cp t).1 ht)).1 (noend (a t) ((cp t).1 ht)).2 h
        exact hz ((ce (show Bond a z t from .inr alt)).2 ht)
      have constant (p q : Point N) (h : Bond a p q) : (C p ∧ I p) ↔ (C q ∧ I q) := by
        have hmem := ce h
        by_cases hp : C p
        · have hq := hmem.1 hp
          rcases h with ep | alt
          · subst q; simpa [hp,hq] using side p hp
          · simpa [hp,hq] using same_side_of_cross (side p hp) (side q hq) alt
        · have hq : ¬ C q := fun h => hp (hmem.2 h)
          simp [hp,hq]
      have hEq := equivGen_invariant (P:=fun t => C t ∧ I t) constant he
      have nz : ¬ I 0 := by simp [I,Between]
      exact fun h => nz (hEq.2 ⟨he,h⟩).2
    let S : Point N → Prop := fun z => ¬ C z ∧ ∀ e, C e → (e.val ≤ z.val ↔ e.val ≤ w.val)
    have sw : S w := ⟨hw,fun _ _ => Iff.rfl⟩
    have s0 : ¬ S 0 := fun hs => hs.1 c0
    have stable (z : Point N) (hs : S z) : S (a z) := by
      have hn : ¬C (a z) := fun h => hs.1 ((cp z).2 h)
      refine ⟨hn,fun e he => ?_⟩
      have h1 := cavity z hs.1 e he
      have h2 := hs.2 e he
      have ne1 : e.val ≠ z.val := fun h => hs.1 (Fin.ext h ▸ he)
      have ne2 : e.val ≠ (a z).val := fun h => hn (Fin.ext h ▸ he)
      unfold Between at h1
      omega
    have cv : OrderConvex S := by
      intro x y z sx sz hxy hyz
      have xy : x.val ≤ y.val := hxy
      have yz : y.val ≤ z.val := hyz
      constructor
      · intro cy
        have h1 := sx.2 y cy
        have h2 := sz.2 y cy
        have e : y=x := Fin.ext (by omega)
        exact sx.1 (e ▸ cy)
      · intro e he
        have h1 := sx.2 e he
        have h2 := sz.2 e he
        omega
    exact hnot ⟨S,⟨w,sw⟩,s0,perm_closed a S stable,cv⟩

#print axioms chordConnected_iff
end A006415.Audit
