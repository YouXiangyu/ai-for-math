import OMAReductions.R_oeis_a351458_R1

namespace A351458Progress

open OMA.S_oeis_a351458 OMA.R_oeis_a351458_R1

/-- All perfect inputs, without a parity assumption. -/
theorem perfect_case {m : ℕ} (hm : 0 < m) (h : sigma m = 2*m) :
    IsTerm m ↔ sigma m ∣ sigma (sigma m) := by
  apply prime_index_case 0 m hm
  · simp
  · simpa [Nat.nth_prime_zero_eq_two] using h

/-- All even triperfect inputs. -/
theorem even_triperfect_case {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (h : sigma m = 3*m) :
    IsTerm m ↔ sigma m ∣ sigma (sigma m) := by
  apply prime_index_case 1 m hm
  · simpa [Nat.nth_prime_zero_eq_two] using he
  · simpa [Nat.nth_prime_one_eq_three] using h

end A351458Progress

#print axioms OMA.R_oeis_a351458_R1.sigma_dvd_sigma_prime_power_mul_iff
#print axioms OMA.R_oeis_a351458_R1.prime_index_case
#print axioms OMA.R_oeis_a351458_R1.prime_power_case_criterion
#print axioms OMA.R_oeis_a351458_R1.main
#print axioms A351458Progress.perfect_case
#print axioms A351458Progress.even_triperfect_case
