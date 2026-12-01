import OMAStatements.S_oeis_a349576

namespace A349576Progress

open OMA.S_oeis_a349576

private def next (x y : ℕ) := (y + x) / y.gcd x + 1

private theorem pair_step (n : ℕ) :
    pair (n + 1) = ((pair n).2, next (pair n).1 (pair n).2) := rfl

private theorem next_ge_three {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 3 ≤ next x y := by
  have h₁ := Nat.gcd_le_left x hy
  have h₂ := Nat.gcd_le_right y hx
  have hg := Nat.gcd_pos_of_pos_left x hy
  have hq : 2 ≤ (y + x) / y.gcd x := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  unfold next
  omega

private theorem gcd_odd {x y : ℕ} (hy : y % 2 = 1) : y.gcd x % 2 = 1 := by
  by_contra! h
  have hd : 2 ∣ y.gcd x := by omega
  have := hd.trans (Nat.gcd_dvd_left y x)
  omega

private theorem next_odd {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    next x y % 2 = 1 := by
  have hd := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  have he := congrArg (fun t : ℕ => t % 2) (Nat.div_mul_cancel hd)
  have hg := gcd_odd (x := x) hy
  change ((y + x) / y.gcd x * y.gcd x) % 2 = (y + x) % 2 at he
  rw [Nat.mul_mod, Nat.add_mod y x, hx, hy, hg] at he
  simp at he
  unfold next
  omega

private theorem pair_properties (n : ℕ) :
    (pair n).1 % 2 = 1 ∧ (pair n).2 % 2 = 1 ∧ 3 ≤ (pair n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pair_step]
    obtain ⟨hx, hy, hge⟩ := ih
    exact ⟨hy, next_odd hx hy, next_ge_three (by omega) (by omega)⟩

private theorem pair_ne_33 (n : ℕ) : pair n ≠ (3, 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro he
    rw [pair_step, Prod.mk.injEq] at he
    obtain ⟨hy, hn⟩ := he
    rw [hy] at hn
    let x := (pair n).1
    change (3 + x) / Nat.gcd 3 x + 1 = 3 at hn
    have hd := Nat.dvd_add (Nat.gcd_dvd_left 3 x) (Nat.gcd_dvd_right 3 x)
    have hm := Nat.div_mul_cancel hd
    have hg := Nat.gcd_dvd_left 3 x
    have hle := Nat.gcd_le_left x (by decide : 0 < 3)
    have hd₂ : (3 + x) / Nat.gcd 3 x = 2 := by omega
    rw [hd₂] at hm
    have hx : x = 3 := by
      interval_cases h : Nat.gcd 3 x <;> simp_all <;> omega
    exact ih (Prod.ext hx hy)

private theorem height_gt_three (n : ℕ) : 3 < max (pair n).1 (pair n).2 := by
  cases n with
  | zero => decide
  | succ n =>
    have hx : 3 ≤ (pair (n+1)).1 := (pair_properties n).2.2
    have hy := (pair_properties (n+1)).2.2
    have hne := pair_ne_33 (n+1)
    by_contra! h
    have ha := (max_le_iff.mp h).1
    have hb := (max_le_iff.mp h).2
    exact hne (Prod.ext (by omega) (by omega))

private theorem next_lt_bound {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B)
    (hb : 3 < B) (hg : 3 ≤ y.gcd x) : next x y < B := by
  have hp : 0 < y.gcd x := by omega
  have hc : y + x < (B - 1) * y.gcd x := by
    have hm := Nat.mul_le_mul_left (B-1) hg
    omega
  have hq := (Nat.div_lt_iff_lt_mul hp).mpr hc
  unfold next
  omega

/-- For the orbit starting at (1,5), every tail contains two consecutive coprime terms. -/
theorem infinitely_often_coprime (N : ℕ) :
    ∃ n, N ≤ n ∧ (pair n).1.Coprime (pair n).2 := by
  classical
  by_contra! hall
  let height (n : ℕ) := max (pair n).1 (pair n).2
  have ex : ∃ b, ∃ n, N ≤ n ∧ height n = b := ⟨height N, N, le_rfl, rfl⟩
  obtain ⟨i, hi, hei⟩ := Nat.find_spec ex
  let B := height i
  have hB : 3 < B := height_gt_three i
  have larged (k : ℕ) (hk : N ≤ k) : 3 ≤ (pair k).2.gcd (pair k).1 := by
    have hne := hall k hk
    change (pair k).1.gcd (pair k).2 ≠ 1 at hne
    rw [Nat.gcd_comm] at hne
    have hod := gcd_odd (x := (pair k).1) (pair_properties k).2.1
    omega
  have hx : (pair i).1 ≤ B := le_max_left _ _
  have hy : (pair i).2 ≤ B := le_max_right _ _
  have hz : (pair (i+1)).2 < B := next_lt_bound hx hy hB (larged i hi)
  have hw : (pair (i+2)).2 < B :=
    next_lt_bound (x := (pair (i+1)).1) (y := (pair (i+1)).2)
      hy hz.le hB (larged (i+1) (by omega))
  have hsmall : height (i+2) < B := max_lt hz hw
  have hmin := Nat.find_min' ex (show ∃ n, N ≤ n ∧ height n = height (i+2) from
    ⟨i+2, by omega, rfl⟩)
  change height (i + 2) < height i at hsmall
  omega

private theorem third_not_return {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1)
    (h₁ : next y (y+x+1) = x) (h₂ : next (y+x+1) x = y) : False := by
  let z := y+x+1
  let d := z.gcd y
  let e := x.gcd z
  have hd : (x-1) * d = z+y := by
    have hc := Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left z y) (Nat.gcd_dvd_right z y))
    change (z+y) / d + 1 = x at h₁
    have he : (z+y) / d = x-1 := by omega
    exact he ▸ hc
  have he : (y-1) * e = x+z := by
    have hc := Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right x z))
    change (x+z) / e + 1 = y at h₂
    have hv : (x+z) / e = y-1 := by omega
    exact hv ▸ hc
  have dodd : d % 2 = 1 := gcd_odd (x := y) (by dsimp [z]; omega)
  have eodd : e % 2 = 1 := gcd_odd (x := z) hxo
  have hd3 : 3 ≤ d := by
    by_contra! hn
    have h : d = 1 := by omega
    rw [h, Nat.mul_one] at hd
    dsimp [z] at hd
    omega
  have he3 : 3 ≤ e := by
    by_contra! hn
    have h : e = 1 := by omega
    rw [h, Nat.mul_one] at he
    dsimp [z] at he
    omega
  have hdlo := Nat.mul_le_mul_left (x-1) hd3
  have helo := Nat.mul_le_mul_left (y-1) he3
  rw [hd] at hdlo
  rw [he] at helo
  have hone : 5 ≤ d ∨ 5 ≤ e := by
    by_contra! hn
    have h₃ : d = 3 := by omega
    have h₄ : e = 3 := by omega
    rw [h₃] at hd
    rw [h₄] at he
    dsimp [z] at hd he
    omega
  have hbound : x ≤ 7 ∧ y ≤ 7 := by
    dsimp [z] at hdlo helo
    rcases hone with h | h
    · have h' := Nat.mul_le_mul_left (x-1) h
      rw [hd] at h'
      dsimp [z] at h'
      omega
    · have h' := Nat.mul_le_mul_left (y-1) h
      rw [he] at h'
      dsimp [z] at h'
      omega
  obtain ⟨_, _⟩ := hbound
  have vx : x = 3 ∨ x = 5 ∨ x = 7 := by omega
  have vy : y = 3 ∨ y = 5 ∨ y = 7 := by omega
  rcases vx with rfl | rfl | rfl <;> rcases vy with rfl | rfl | rfl <;> revert h₁ h₂ <;> decide

private theorem first_shift (N p : ℕ) (hper : ∀ n, N ≤ n → a (n+p) = a n)
    (k : ℕ) (hk : N ≤ k) : (pair (k+p)).1 = (pair k).1 := by
  have hh := hper (k+1) (by omega)
  rw [show k+1+p=k+p+1 by omega] at hh
  simpa [a] using hh

/-- The particular sequence has no eventual period one, two, or three. -/
theorem no_eventual_period_le_three (N p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 3) :
    ¬ (∀ n, N ≤ n → a (n+p) = a n) := by
  intro hall
  obtain ⟨i, hi, hcop⟩ := infinitely_often_coprime (max N 1)
  have hni : N ≤ i := (le_max_left N 1).trans hi
  have hip : 1 ≤ i := (le_max_right N 1).trans hi
  let x := (pair i).1
  let y := (pair i).2
  let z := y+x+1
  have hx3 : 3 ≤ x := by
    obtain ⟨j, hj⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    simpa [x, hj, pair_step] using (pair_properties j).2.2
  have hy3 : 3 ≤ y := (pair_properties i).2.2
  have hxo : x % 2 = 1 := (pair_properties i).1
  have hyo : y % 2 = 1 := (pair_properties i).2.1
  have hz : next x y = z := by
    have hc : y.gcd x = 1 := hcop.symm
    simp [next, z, hc]
  have his : pair (i+1) = (y,z) := by
    change (y, next x y) = (y,z)
    rw [hz]
  have hits : pair (i+2) = (z, next y z) := by
    rw [show i+2=(i+1)+1 by omega, pair_step, his]
  have hith : pair (i+3) = (next y z, next z (next y z)) := by
    rw [show i+3=(i+2)+1 by omega, pair_step, hits]
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
  · have he := first_shift N 1 hall (i+1) (by omega)
    change (pair (i+2)).1 = (pair (i+1)).1 at he
    rw [hits, his] at he
    change z = y at he
    dsimp [z] at he
    omega
  · have he := first_shift N 2 hall i hni
    rw [hits] at he
    change z = x at he
    dsimp [z] at he
    omega
  · have h₁ := first_shift N 3 hall i hni
    rw [hith] at h₁
    change next y z = x at h₁
    have h₂ := first_shift N 3 hall (i+1) (by omega)
    rw [show i+1+3=(i+3)+1 by omega, pair_step, hith, his] at h₂
    change next z (next y z) = y at h₂
    rw [h₁] at h₂
    exact third_not_return hx3 hy3 hxo hyo h₁ h₂

end A349576Progress

#print axioms A349576Progress.infinitely_often_coprime
#print axioms A349576Progress.no_eventual_period_le_three
