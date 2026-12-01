import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeylandSix

def value (n : ℕ) := n ^ 6 + 6 ^ n

/-- The product contains every positive residue 1 or 5 modulo 6 up to 6*k.
The exponent 2 on the second factor keeps the product congruent to 1 modulo 6. -/
def wheel : ℕ → ℕ
  | 0 => 1
  | k + 1 => wheel k * ((6*k+1)*(6*k+5)^2)

lemma wheel_mod (k : ℕ) : wheel k % 6 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [wheel, Nat.mul_mod, ih]
      simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod]

lemma wheel_pos (k : ℕ) : 0 < wheel k := by
  have := wheel_mod k
  omega

lemma wheel_dvd_succ (k : ℕ) : wheel k ∣ wheel (k+1) :=
  dvd_mul_right _ _

lemma wheel_mono_dvd {k j : ℕ} (hj : k ≤ j) : wheel k ∣ wheel j := by
  induction j, hj using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact ih.trans (wheel_dvd_succ j)

lemma prime_dvd_wheel {p B : ℕ} (hp : p.Prime) (hlarge : 3 < p) (hB : p ≤ B) :
    p ∣ wheel (B+1) := by
  have h2 : ¬2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hc : p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 := by omega
  apply dvd_trans _ (wheel_mono_dvd (k := p/6+1) (j := B+1) (by omega))
  rw [wheel]
  apply dvd_mul_of_dvd_right
  rcases hc with hc | hc
  · exact dvd_mul_of_dvd_left (hc ▸ dvd_refl _) _
  · exact dvd_mul_of_dvd_right (dvd_pow (hc ▸ dvd_refl _) (by decide : 2 ≠ 0)) _

lemma avoid_prime {n p : ℕ} (hp : p.Prime) (hn : n % 6 = 1 ∨ n % 6 = 5)
    (hm : 3 < p → p ∣ n) : ¬p ∣ value n := by
  intro hv
  change p ∣ n ^ 6 + 6 ^ n at hv
  by_cases h : 3 < p
  · have hn6 : p ∣ n ^ 6 := dvd_pow (hm h) (by decide : 6 ≠ 0)
    have h6 : p ∣ 6 := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hn6).mpr hv)
    have he : p = 2 ∨ p = 3 := by
      have hh : p ∣ 2*3 := h6
      rcases hp.dvd_mul.mp hh with hh | hh
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh)
    omega
  · have hp2 := hp.two_le
    have hp23 : p = 2 ∨ p = 3 := by omega
    have h6 : p ∣ 6 := by rcases hp23 with rfl|rfl <;> decide
    have hpos : n ≠ 0 := by omega
    have hpn : p ∣ n := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow h6 hpos)).mpr hv)
    rcases hp23 with rfl | rfl <;> omega

/-- On each residual progression, the least prime factor is unbounded, even
when the index is required to be arbitrarily large. -/
theorem progression_term (r B N : ℕ) (hr : r = 7 ∨ r = 35) :
    let n := r * wheel (B+1) * (6*N+1)
    N ≤ n ∧ n % 42 = r ∧ B < (value n).minFac := by
  let w := wheel (B+1)
  let n := r*w*(6*N+1)
  have hw : w % 6 = 1 := wheel_mod _
  have hpw : 0 < w := wheel_pos _
  have hnr : n % 42 = r := by
    obtain ⟨j, hj⟩ : ∃ j, w = 6*j+1 := ⟨w/6,by omega⟩
    dsimp [n]
    rw [hj]
    rcases hr with rfl|rfl <;>
      ring_nf <;> simp [Nat.add_mod, Nat.mul_mod]
  have hN : N ≤ n := by
    have hrp : 0 < r := by omega
    have := Nat.mul_pos hrp hpw
    dsimp [n]
    nlinarith
  have hn6 : n % 6 = 1 ∨ n % 6 = 5 := by omega
  have hn : 1 < n := by omega
  have hv : value n ≠ 1 := by
    have hpow : 2 ^ 6 ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
    have hz := Nat.zero_le (6^n)
    dsimp [value]
    omega
  refine ⟨hN,hnr,?_⟩
  by_contra! h
  let p := (value n).minFac
  have hp : p.Prime := Nat.minFac_prime hv
  apply avoid_prime hp hn6 _ (Nat.minFac_dvd _)
  intro hlarge
  have hd : p ∣ w := prime_dvd_wheel hp hlarge h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _


/-- Each residual class contains a full arithmetic progression whose values
have no prime factor at most B. Its common difference is positive. -/
theorem progression (r B : ℕ) (hr : r = 7 ∨ r = 35) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k, (a+d*k) % 42 = r ∧ B < (value (a+d*k)).minFac := by
  refine ⟨r * wheel (B+1), 6*(r*wheel (B+1)), ?_, ?_⟩
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (wheel_pos _))
  · intro k
    simpa only [show r*wheel (B+1)*(6*k+1) = r*wheel (B+1)+6*(r*wheel (B+1))*k by ring] using
      (progression_term r B k hr).2

theorem large_minFac (r B N : ℕ) (hr : r = 7 ∨ r = 35) :
    ∃ n : ℕ, N ≤ n ∧ n % 42 = r ∧ B < (value n).minFac :=
  ⟨_, progression_term r B N hr⟩

end LeylandSix

#print axioms LeylandSix.progression
#print axioms LeylandSix.large_minFac
