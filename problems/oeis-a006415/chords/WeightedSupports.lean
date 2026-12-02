import AllSizes
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset

namespace A006415.SixSlots

/-- Actual labelled red pairings together with their allowed diagonal subsets. -/
def diagonalEntries (j : Nat) : Finset (List Edge × List Edge) :=
  (torusReds.flatMap fun r =>
    ((supports (edges.filter fun e => !boundary e)).filter fun b =>
      b.length == j && joined r b).map (r, ·)).toFinset

def hexSides : Finset Edge := (edges.filter boundary).toFinset

/-- A red pairing, a geometric diagonal support and a set of sides, totalling k blue types. -/
abbrev Shape (k : Nat) :=
  (j : Fin (k+1)) × (diagonalEntries j) × (hexSides.powersetCard (k-j))

private def diagonalNumbers : List Nat := [4,54,150,110,0,0,0,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonalEntries_card :
    ∀ j : Fin 10, (diagonalEntries j).card = diagonalNumbers[j.val]! := by decide

private theorem shape_card (k : Fin 10) :
    Fintype.card (Shape k) = ((List.range 10).map sideExtension)[k.val]! := by
  simp only [Shape, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard]
  have h (j : Fin (k.val+1)) :
      (diagonalEntries j).card = diagonalNumbers[j.val]! :=
    diagonalEntries_card ⟨j.val, by have := j.isLt; have := k.isLt; omega⟩
  simp_rw [h]
  rw [show hexSides.card = 6 by decide, histogram_verified]
  fin_cases k <;> decide

/-- There is one mandatory copy per occupied type.  A vector is a multiset
    of n-k additional copies of the actual k types, indexed in lexicographic
    order.  When n<k the type is empty. -/
abbrev Copies (n k : Nat) : Type := if k ≤ n then Sym (Fin k) (n-k) else Empty

noncomputable instance (n k : Nat) : Fintype (Copies n k) := by
  unfold Copies
  split <;> infer_instance

private theorem copies_zero (k : Nat) :
    Fintype.card (Copies 0 k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    simp [Copies]
  · simp [Copies, hk]

private theorem copies_no_slots (m : Nat) : Fintype.card (Copies (m+1) 0) = 0 := by
  simp [Copies]

theorem copies_card (n k : Nat) :
    Fintype.card (Copies (n+1) (k+1)) = n.choose k := by
  by_cases h : k ≤ n
  · have h₁ : k+1 ≤ n+1 := by omega
    have h₂ : k+1+(n+1-(k+1))-1 = n := by omega
    simp [Copies, h₁, Sym.card_sym_eq_choose, show k + (n-k) = n by omega, Nat.choose_symm h]
  · simp [Copies, Nat.not_le.mpr (show n+1 < k+1 by omega),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- Actual finite red-rooted weighted supports: a polygon configuration and
    a multiset of extra copies distributed among its occupied blue types. -/
abbrev WeightedSupport (n : Nat) :=
  (k : Fin 10) × Shape k × Copies n k

theorem weightedSupport_card (n : Nat) :
    Fintype.card (WeightedSupport n) = redRooted n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod]
  simp_rw [shape_card]
  rw [histogram_verified]
  cases n with
  | zero =>
    simp_rw [copies_zero]
    unfold redRooted
    rw [histogram_verified]
    decide
  | succ m =>
    unfold redRooted
    rw [histogram_verified]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      copies_no_slots, copies_card, Finset.univ_unique, Fin.isValue,
      Fin.default_eq_zero, Finset.sum_singleton, mul_zero, zero_add]
    change _ = 78 * m.choose 0 + (534 * m.choose 1 + (1900 * m.choose 2 + (4050 * m.choose 3 + (5484 * m.choose 4 + (4778 * m.choose 5 + (2604 * m.choose 6 + (810 * m.choose 7 + (110 * m.choose 8 + 0))))))))
    rfl

/-- Read the extra copies as a multiset, with impossible sizes eliminated. -/
def extras {n k : Nat} (w : Copies n k) : Sym (Fin k) (n-k) := by
  by_cases h : k ≤ n
  · simpa [Copies, h] using w
  · have e : Empty := by simpa [Copies, h] using w
    exact e.elim

def multiplicity {n k : Nat} (w : Copies n k) (i : Fin k) : Nat :=
  1 + (extras w).toMultiset.count i

theorem multiplicity_pos {n k : Nat} (w : Copies n k) (i : Fin k) :
    0 < multiplicity w i := by unfold multiplicity; omega

theorem multiplicity_total {n k : Nat} (w : Copies n k) :
    ∑ i, multiplicity w i = n := by
  have hk : k ≤ n := by
    by_contra hn
    have e : Empty := by simpa [Copies, hn] using w
    exact e.elim
  have hc : ∑ i : Fin k, (extras w).toMultiset.count i = n-k := by
    rw [Multiset.sum_count_eq_card (by simp)]
    exact (extras w).prop
  simp only [multiplicity, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, hc]
  omega

theorem weightedSupport_irvine (n : Nat) :
    (2*n+6) * Nat.card (WeightedSupport n) = 6 * irvine n := by
  rw [Nat.card_eq_fintype_card, weightedSupport_card, redRooted_irvine]

end A006415.SixSlots
