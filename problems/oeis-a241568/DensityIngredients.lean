import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Arithmetic ingredients of the density-one argument in DENSITY.md.
The analytic use of the prime number theorem in arithmetic progressions
is in the written proof. -/
namespace FibonacciDensity

theorem period_twelve (n : ℕ) :
    Nat.fib (n + 13) % 8 = Nat.fib (n + 1) % 8 := by
  have h := Nat.fib_add n 12
  change Nat.fib (n + 13) = _ at h
  rw [show Nat.fib 12 = 144 by decide, show Nat.fib (12 + 1) = 233 by decide] at h
  omega

theorem fibonacci_five_mod_eight (k : ℕ) : Nat.fib (12 * k + 5) % 8 = 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [show 12 * (k + 1) + 5 = (12 * k + 4) + 13 by omega]
      exact (period_twelve (12 * k + 4)).trans ih

theorem fibonacci_nonsquare (k : ℕ) : ¬ IsSquare (Nat.fib (12 * k + 5)) := by
  rintro ⟨a, ha⟩
  have h := fibonacci_five_mod_eight k
  rw [ha, Nat.mul_mod] at h
  have bound := Nat.mod_lt a (show 0 < 8 by decide)
  generalize a % 8 = t at h bound
  interval_cases t <;> norm_num at h

theorem coprime_fibonacci {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.Coprime (Nat.fib m) (Nat.fib n) := by
  unfold Nat.Coprime
  rw [← Nat.fib_gcd, h.gcd_eq_one]
  decide

end FibonacciDensity
