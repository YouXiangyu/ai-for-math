import SixSlots

namespace A006415.SixSlots

/-- Multiplicities of s present chord types are positive with sum n.
    For n>0 they are counted by choosing s-1 cuts in n-1 gaps. -/
def redRooted (n : Nat) : Nat :=
  let h := (List.range 10).map sideExtension
  match n with
  | 0 => h[0]!
  | m+1 => ((List.range 9).map fun i => h[i+1]! * Nat.choose m i).sum

private theorem redRooted_succ (m : Nat) :
    redRooted (m+1) = 78 * m.choose 0 + 534 * m.choose 1 +
      1900 * m.choose 2 + 4050 * m.choose 3 + 5484 * m.choose 4 +
      4778 * m.choose 5 + 2604 * m.choose 6 + 810 * m.choose 7 +
      110 * m.choose 8 := by
  unfold redRooted
  rw [histogram_verified]
  change 78 * m.choose 0 + (534 * m.choose 1 + (1900 * m.choose 2 +
    (4050 * m.choose 3 + (5484 * m.choose 4 + (4778 * m.choose 5 +
    (2604 * m.choose 6 + (810 * m.choose 7 + (110 * m.choose 8 + 0)))))))) = _
  omega

/-- The cycle-rooted support model, for every size, in the four-term binomial basis. -/
theorem redRooted_basis (n : Nat) : redRooted n =
    4 * (n+5).choose 5 + 54 * (n+5).choose 6 +
    150 * (n+5).choose 7 + 110 * (n+5).choose 8 := by
  cases n with
  | zero =>
    unfold redRooted
    rw [histogram_verified]
    decide
  | succ m =>
    rw [redRooted_succ]
    simp only [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_zero_right]
    simp only [Nat.succ_eq_add_one]
    ring

/-- Both sides count a red mark and an arbitrary dart after multiplication by 6. -/
theorem redRooted_irvine (n : Nat) :
    (2*n+6) * redRooted n = 6 * irvine n := by
  rw [redRooted_basis]
  have h := A006415.census_identity n
  zify
  linear_combination 2 * h

/-- An explicit interface to the existing independently defined dart count.
    The hypothesis is the geometric double-counting bijection, not a computation. -/
theorem irvine_of_marking (bridge : ∀ n, 6 * mapCount n = (2*n+6) * redRooted n) :
    IrvineConjecture := by
  intro n
  have h := (bridge n).trans (redRooted_irvine n)
  omega

end A006415.SixSlots
