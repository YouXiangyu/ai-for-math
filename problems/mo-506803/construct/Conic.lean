import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
A conic on the double cover A⁴ + B⁴ + C⁴ = 2 W² yields squarefree
coefficients n outside the Eisenstein norm family. Their least prime
factor can be required to exceed any prescribed bound.
-/

namespace NakaoConic

/-- The conic C² = (A+B)² + 6(A-B)² has a rational parametrization.
On it 4W = 3(A+B)² + 17(A-B)². -/
theorem family {m t n d : ℕ} (hd : d ≠ 0)
    (h : 3 * m ^ 4 + 32 * m ^ 2 * t ^ 2 + 108 * t ^ 4 = n * d ^ 2) :
    ∃ A B C D : ℤ, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : ℤ) ^ 2 * D ^ 4 := by
  have hz : 3 * (m : ℤ) ^ 4 + 32 * (m : ℤ) ^ 2 * t ^ 2 + 108 * (t : ℤ) ^ 4 =
      (n : ℤ) * (d : ℤ) ^ 2 := by exact_mod_cast h
  refine ⟨(m : ℤ) ^ 2 + 2 * m * t - 6 * (t : ℤ) ^ 2,
    (m : ℤ) ^ 2 - 2 * m * t - 6 * (t : ℤ) ^ 2, 2 * ((m : ℤ) ^ 2 + 6 * (t : ℤ) ^ 2),
    d, by exact_mod_cast hd, ?_⟩
  rw [show 2 * (n : ℤ) ^ 2 * (d : ℤ) ^ 4 = 2 * ((n : ℤ) * (d : ℤ) ^ 2) ^ 2 by ring, ← hz]
  ring

/-- Choose a multiple of 290 that is divisible by every small number coprime to 3. -/
private theorem multiple (M : ℕ) :
    ∃ t : ℕ, Nat.Coprime 3 t ∧ 290 ∣ t ∧ ∀ k ≤ M, Nat.Coprime 3 k → k ∣ t := by
  induction M with
  | zero =>
    refine ⟨290, by decide, dvd_refl _, ?_⟩
    intro k hk hc
    have : k = 0 := by omega
    subst k
    exact absurd hc (by decide)
  | succ M ih =>
    obtain ⟨t, ht, h290, hall⟩ := ih
    by_cases h : Nat.Coprime 3 (M + 1)
    · refine ⟨t * (M + 1), ht.mul_right h, dvd_mul_of_dvd_left h290 _, ?_⟩
      intro k hk hc
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (hall k (by omega) hc) _
    · refine ⟨t, ht, h290, ?_⟩
      intro k hk hc
      have hne : k ≠ M + 1 := fun he => h (he ▸ hc)
      exact hall k (by omega) hc

private theorem square_mod (a : ℕ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  rw [sq, Nat.mul_mod]
  rcases show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega with h | h | h <;> rw [h] <;> decide

private theorem residue {t d n : ℕ} (ht : Nat.Coprime 3 t)
    (h : d ^ 2 * n = 3 + t ^ 2 * (32 + 108 * t ^ 2)) : n % 3 = 2 := by
  have ht0 := Nat.prime_three.coprime_iff_not_dvd.mp ht
  have ht1 : t ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases show t % 3 = 1 ∨ t % 3 = 2 by omega with h1 | h1 <;> rw [h1]
  have e := congrArg (· % 3) h
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (t ^ 2), ht1] at e
  have hl : (32 + 108 * t ^ 2) % 3 = 2 := by omega
  rw [hl] at e
  rcases square_mod d with hd | hd <;> rw [hd] at e <;> omega

theorem excludes_norm {n : ℕ} (h : n % 3 = 2) :
    ¬ ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2 := by
  rintro ⟨p, q, he⟩
  have hn : (n : ℤ) % 3 = 2 := by exact_mod_cast h
  rw [he, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod, sq, Int.mul_emod] at hn
  rcases show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega with hq | hq | hq <;>
    rw [hq] at hn <;> contradiction

/-- Solutions in H3 with no nontrivial divisor at most M, for arbitrary M. -/
theorem unbounded (M : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ Nat.Coprime n 290 ∧ M < n ∧ 1000 < n ∧
      (∀ k : ℕ, k ∣ n → k ≤ M → k = 1) ∧ n % 3 = 2 ∧
      (¬ ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2) ∧
      (∃ t d : ℕ, d ≠ 0 ∧ 3 + 32 * t ^ 2 + 108 * t ^ 4 = n * d ^ 2) ∧
      ∃ A B C D : ℤ, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : ℤ) ^ 2 * D ^ 4 := by
  obtain ⟨t, ht, h290, hall⟩ := multiple (max M 1000)
  obtain ⟨n, d, _, hd, he, hsq⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < 3 + t ^ 2 * (32 + 108 * t ^ 2) by omega)
  have hn := residue ht he
  have h3n : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hnt : Nat.Coprime n t := by
    apply Nat.Coprime.of_dvd_left (dvd_mul_left n (d ^ 2))
    rw [he, sq t, mul_assoc t t, Nat.coprime_add_mul_left_left]
    exact ht
  have hk : ∀ k : ℕ, k ∣ n → k ≤ max M 1000 → k = 1 := by
    intro k hkn hle
    exact (Nat.Coprime.of_dvd_left hkn hnt).eq_one_of_dvd
      (hall k hle (Nat.Coprime.of_dvd_right hkn h3n))
  have hbig : max M 1000 < n := by
    by_contra! hle
    have := hk n (dvd_refl _) hle
    omega
  have hw : 3 + 32 * t ^ 2 + 108 * t ^ 4 = n * d ^ 2 := by
    rw [mul_comm n, he]
    ring
  refine ⟨n, hsq, Nat.Coprime.of_dvd_right h290 hnt, by omega, by omega,
    fun k hkn hle => hk k hkn (by omega), hn, excludes_norm hn, ⟨t, d, hd.ne', hw⟩, ?_⟩
  exact family (m := 1) (t := t) hd.ne' (by simpa using hw)

end NakaoConic
