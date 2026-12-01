import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-! A direct labelled-dart target for A006415 and the algebraic part of the proof.
The combinatorial proof connecting the finite census to this target is in README.md. -/
namespace A006415

abbrev Dart (n : ℕ) := Fin (2 * (n + 3))

noncomputable def cycles {n : ℕ} (r : Equiv.Perm (Dart n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => ∀ j : ℕ, x ≤ (r ^ j) x).card

def connected {n : ℕ} (r a : Equiv.Perm (Dart n)) (edges : Finset (Dart n)) : Prop :=
  ∀ x y : Dart n, Relation.ReflTransGen
    (fun u v => r u = v ∨ (u ∈ edges ∧ a u = v)) x y

structure MapData (n : ℕ) where
  rotation : Equiv.Perm (Dart n)
  partner : Equiv.Perm (Dart n)
  tree : Finset (Dart n)

def MapData.Valid {n : ℕ} (d : MapData n) : Prop :=
  let r := d.rotation
  let a := d.partner
  a * a = 1 ∧ (∀ x, a x ≠ x) ∧ cycles r = n + 1 ∧ cycles (r * a) = 2 ∧
  connected r a Finset.univ ∧
  (∀ x y, x ≠ y → (∃ j : ℕ, (r ^ j) x = y) →
    connected (r * Equiv.swap x y) a Finset.univ) ∧
  (∀ x, x ∈ d.tree ↔ a x ∈ d.tree) ∧ d.tree.card = 2 * n ∧ connected r a d.tree

/-- Dart 0 is the root. The remaining labels may be permuted freely. -/
noncomputable def mapCount (n : ℕ) : ℕ :=
  Nat.card {d : MapData n // d.Valid} / (2 * (n + 3) - 1).factorial

def irvine (n : ℕ) : ℕ :=
  4 * (n + 4).choose 4 + 84 * (n + 4).choose 5 + 456 * (n + 4).choose 6 +
  996 * (n + 4).choose 7 + 950 * (n + 4).choose 8 + 330 * (n + 4).choose 9

/-- The full question uses the map count, independently of the proposed formula. -/
def IrvineConjecture : Prop := ∀ n, mapCount n = irvine n

private theorem choose_step (n k : ℕ) :
    ((n : ℤ) + 5) * ((n + 4).choose k : ℤ) =
      (((n + 4).choose k : ℤ) + (n + 4).choose (k + 1)) * (k + 1 : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (n + 4) k
  rw [Nat.choose_succ_succ'] at h
  exact_mod_cast h

/-- The four computed orbit weights give precisely Irvine's six coefficients.
The factor 3 clears both denominators in the kernel table. -/
theorem census_identity (n : ℕ) :
    2 * ((n : ℤ) + 3) *
      (2 * ((n + 5).choose 5 : ℤ) + 27 * (n + 5).choose 6 +
       75 * (n + 5).choose 7 + 55 * (n + 5).choose 8) = 3 * (irvine n : ℤ) := by
  let b (i : ℕ) : ℤ := (n + 4).choose i
  change 2 * ((n : ℤ) + 3) *
    (2 * ((n + 5).choose 5 : ℤ) + 27 * (n + 5).choose 6 +
     75 * (n + 5).choose 7 + 55 * (n + 5).choose 8) = _
  have pascal (k : ℕ) : ((n + 5).choose (k + 1) : ℤ) = b k + b (k + 1) := by
    dsimp only [b]
    exact_mod_cast Nat.choose_succ_succ' (n + 4) k
  rw [show ((n + 5).choose 5 : ℤ) = _ from pascal 4,
      show ((n + 5).choose 6 : ℤ) = _ from pascal 5,
      show ((n + 5).choose 7 : ℤ) = _ from pascal 6,
      show ((n + 5).choose 8 : ℤ) = _ from pascal 7]
  unfold irvine
  push_cast
  dsimp only [b]
  linear_combination 4 * choose_step n 4 + 58 * choose_step n 5 +
    204 * choose_step n 6 + 260 * choose_step n 7 + 110 * choose_step n 8

end A006415
