import RootLabels
import RootIndex
import Mathlib.GroupTheory.Perm.Fin

namespace A006415.ChordProof
open Equiv Equiv.Perm

abbrev clockwise (n : ℕ) : Perm (Dart n) := finRotate (2*(n+3))

def flipBlue {n : ℕ} (d : ValidMaps n) : Perm (Dart n) :=
  Audit.partialPartner d.val.partner d.val.tree d.property.1 d.property.2.2.2.2.2.2.1

def contour {n : ℕ} (d : ValidMaps n) : Perm (Dart n) := d.val.rotation * flipBlue d

private theorem partial_square {n : ℕ} (a : Perm (Dart n)) (t : Finset (Dart n))
    (ha : a*a = 1) (ht : ∀ z, z ∈ t ↔ a z ∈ t) :
    Audit.partialPartner a t ha ht * Audit.partialPartner a t ha ht = 1 := by
  apply Equiv.ext
  intro z
  have hz : a (a z) = z := congrArg (fun (s : Perm (Dart n)) => s z) ha
  change (if (if z ∈ t then a z else z) ∈ t then a (if z ∈ t then a z else z)
          else (if z ∈ t then a z else z)) = z
  by_cases h : z ∈ t
  · simp [h, (ht _).1 h, hz]
  · simp [h]

private theorem flipBlue_relabel {n : ℕ} (g : RootGroup n) (d : ValidMaps n) :
    flipBlue (g • d) = g.val * flipBlue d * g.val⁻¹ := by
  apply Equiv.ext
  intro z
  obtain ⟨z, rfl⟩ := g.val.surjective z
  change (if g.val z ∈ d.val.tree.map g.val.toEmbedding then (g.val * d.val.partner * g.val⁻¹) (g.val z)
          else g.val z) = (g.val * flipBlue d * g.val⁻¹) (g.val z)
  simp [mul_apply]
  change (if z ∈ d.val.tree then g.val (d.val.partner z) else g.val z) =
      g.val (if z ∈ d.val.tree then d.val.partner z else z)
  split <;> rfl

theorem contour_relabel {n : ℕ} (g : RootGroup n) (d : ValidMaps n) :
    contour (g • d) = g.val * contour d * g.val⁻¹ := by
  unfold contour
  rw [flipBlue_relabel]
  change (g.val*d.val.rotation*g.val⁻¹) * (g.val*flipBlue d*g.val⁻¹) = _
  group

abbrev Canonical (n : ℕ) := {d : RedLabelled n // contour d.val = clockwise n}

private theorem rotation_root_rigid {n : ℕ} (g : RootGroup n)
    (h : g.val * clockwise n * g.val⁻¹ = clockwise n) : g = 1 := by
  have hm : ∀ z, clockwise n z ≠ z := by
    intro z
    apply mem_support.mp
    rw [support_finRotate_of_le (by omega : 2 ≤ 2*(n+3))]
    exact Finset.mem_univ _
  have hp (k : ℕ) : g.val * (clockwise n)^k * g.val⁻¹ = (clockwise n)^k := by
    rw [← conj_pow, h]
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le (by omega : 2 ≤ 2*(n+3))).exists_pow_eq (hm 0) (hm z)
  change g.val z = z
  have hg : g.val 0 = 0 := g.property
  have hi : g.val⁻¹ 0 = 0 := g.val.injective (by simp [hg])
  have key := congrArg (fun (p : Perm (Dart n)) => p 0) (hp k)
  simpa only [mul_apply, hi, hk] using key

/-- A tree-contour numbering fixes the root and takes every contour step to the
cyclic successor. This is the only input to quotient normalization. -/
def HasRootedNumbering {n : ℕ} (d : RedLabelled n) : Prop :=
  ∃ g : RootGroup n, ∀ z, g.val (contour d.val z) = clockwise n (g.val z)

private theorem canonical_injective (n : ℕ) :
    Function.Injective (fun x : Canonical n => (Quotient.mk'' x.val : RedRootedClasses n)) := by
  intro x y he
  obtain ⟨g, hg⟩ := Quotient.exact' he
  have hh : g • y.val.val = x.val.val := congrArg Subtype.val hg
  have hc := contour_relabel g y.val.val
  rw [hh, x.property, y.property] at hc
  have eg := rotation_root_rigid g hc.symm
  subst g
  apply Subtype.ext
  simpa using hg.symm

noncomputable def redClassEquivCanonical (n : ℕ) (number : ∀ d : RedLabelled n, HasRootedNumbering d) :
    RedRootedClasses n ≃ Canonical n :=
  (Equiv.ofBijective _ ⟨canonical_injective n, by
    intro q
    induction q using Quotient.inductionOn' with
    | _ d =>
      obtain ⟨g, hg⟩ := number d
      have hc : contour (g • d.val) = clockwise n := by
        rw [contour_relabel]
        apply Equiv.ext
        intro z
        obtain ⟨z,rfl⟩ := g.val.surjective z
        simpa [mul_apply] using hg z
      refine ⟨⟨g • d, hc⟩, Quotient.sound' ?_⟩
      exact ⟨g,rfl⟩⟩).symm

/-- Colored pairings on canonically numbered positions. Supplying an edge
involution and an invariant blue-dart set determines the rotation. -/
structure ColoredPairing (n : ℕ) where
  partner : Perm (Dart n)
  blue : Finset (Dart n)
  invol : partner * partner = 1
  stable : ∀ z, z ∈ blue ↔ partner z ∈ blue

def ColoredPairing.decode {n : ℕ} (p : ColoredPairing n) : MapData n :=
  ⟨clockwise n * Audit.partialPartner p.partner p.blue p.invol p.stable, p.partner, p.blue⟩

abbrev RedDiagrams (n : ℕ) := {p : ColoredPairing n // p.decode.Valid ∧ (0 : Dart n) ∉ p.blue}

private def encode {n : ℕ} (d : Canonical n) : ColoredPairing n :=
  ⟨d.val.val.val.partner, d.val.val.val.tree, d.val.val.property.1, d.val.val.property.2.2.2.2.2.2.1⟩

private theorem decode_encode {n : ℕ} (d : Canonical n) : (encode d).decode = d.val.val.val := by
  have hc := d.property
  have hb : flipBlue d.val.val * flipBlue d.val.val = 1 := partial_square _ _ _ _
  have hr : clockwise n * flipBlue d.val.val = d.val.val.val.rotation := by
    calc
      _ = contour d.val.val * flipBlue d.val.val := congrArg (· * flipBlue d.val.val) hc.symm
      _ = _ := by rw [contour, mul_assoc, hb, mul_one]
  cases d with
  | mk d hc =>
    rcases d with ⟨⟨⟨r,a,t⟩,hv⟩,hred⟩
    exact congrArg (fun r' => MapData.mk r' a t) hr

def canonicalEquivDiagram (n : ℕ) : Canonical n ≃ RedDiagrams n where
  toFun d := ⟨encode d, (decode_encode d) ▸ d.val.val.property, d.val.property⟩
  invFun p := ⟨⟨⟨p.val.decode, p.property.1⟩,p.property.2⟩,by
    let b := Audit.partialPartner p.val.partner p.val.blue p.val.invol p.val.stable
    change clockwise n * b * b = clockwise n
    rw [mul_assoc, show b*b = 1 from partial_square _ _ _ _, mul_one]⟩
  left_inv d := Subtype.ext (Subtype.ext (Subtype.ext (decode_encode d)))
  right_inv p := by cases p with | mk p hp => cases p; rfl

theorem valid_hasRootedNumbering {n : ℕ} (d : RedLabelled n) : HasRootedNumbering d := by
  obtain ⟨e, ⟨h0,he⟩, _⟩ := Audit.valid_root_index d.val.val d.val.property
  exact ⟨⟨e,h0⟩,he⟩

noncomputable def redClassEquivDiagram (n : ℕ) :
    RedRootedClasses n ≃ RedDiagrams n :=
  (redClassEquivCanonical n valid_hasRootedNumbering).trans (canonicalEquivDiagram n)

#print axioms mapCount_eq_card_rootedClasses
#print axioms red_root_ratio
#print axioms redClassEquivDiagram
end A006415.ChordProof
