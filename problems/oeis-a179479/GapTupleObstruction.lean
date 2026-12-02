import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A two-adic obstruction for prime-gap tuple constructions

For denominator two the later gap has exactly one more factor of two
than the earlier gap. A subset whose pairwise distances all have the
same two-adic valuation parity cannot contain any such triple.
-/

namespace GapTupleObstruction

def valuation (n : ℕ) : ℕ := n.factorization 2

private theorem val_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation (a*b) = valuation a + valuation b := by
  simp [valuation,Nat.factorization_mul ha hb]

private theorem val_two : valuation 2 = 1 := by
  simp [valuation,Nat.prime_two.factorization]

private theorem val_odd {n : ℕ} (hn : ¬2 ∣ n) : valuation n = 0 :=
  Nat.factorization_eq_zero_of_not_dvd hn

private theorem odd_multiplier {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hden : ((a : ℚ)/b).den = 2) : ∃ o : ℕ, ¬2 ∣ o ∧ o*b=a*2 := by
  let r : ℚ := (a:ℚ)/b
  change r.den = 2 at hden
  have hpos : 0 < r := by dsimp [r]; positivity
  have hnpos : 0 < r.num := Rat.num_pos.mpr hpos
  have hncast : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnpos.le
  have hred := r.reduced
  rw [hden] at hred
  have hnodiv : ¬ 2 ∣ r.num.natAbs := Nat.prime_two.coprime_iff_not_dvd.mp hred.symm
  have hrat : (r.num : ℚ) / 2 = (a:ℚ)/b := by
    simpa only [hden,Nat.cast_ofNat] using r.num_div_den
  have heq := (div_eq_div_iff (by norm_num : (2:ℚ) ≠ 0) (by positivity : (b:ℚ) ≠ 0)).mp hrat
  have hint : r.num * b = (a:ℤ)*2 := by exact_mod_cast heq
  rw [←hncast] at hint
  have hnat : r.num.natAbs * b = a*2 := by exact_mod_cast hint
  exact ⟨_,hnodiv,hnat⟩

/-- The reduced denominator fixes the difference between the two valuations. -/
theorem valuation_of_den_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hden : ((a : ℚ)/b).den = 2) : valuation b = valuation a + 1 := by
  obtain ⟨o,ho,hnat⟩ := odd_multiplier ha hb hden
  have hv := congrArg valuation hnat
  rw [val_mul (by rintro rfl; exact ho (dvd_zero _)) hb.ne',val_mul ha.ne' (by decide),val_two,val_odd ho,zero_add] at hv
  exact hv

def Uniform (c : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → valuation (y-x) % 2 = c

theorem uniform_avoids {S : Finset ℕ} {c x y z : ℕ} (h : Uniform c S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z) :
    ((((y-x : ℕ) : ℚ) / ((z-y : ℕ) : ℚ)).den ≠ 2) := by
  intro hd
  have he := valuation_of_den_two (Nat.sub_pos_of_lt hxy) (Nat.sub_pos_of_lt hyz) hd
  have h₁ := h x hx y hy hxy
  have h₂ := h y hy z hz hyz
  omega

private def lift (bit : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun x => 2*x+bit)

private def child (S : Finset ℕ) (bit : ℕ) : Finset ℕ :=
  (S.filter (fun x => x%2=bit)).image (fun x => x/2)

private theorem lift_card (bit : ℕ) (S : Finset ℕ) : (lift bit S).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y h
  change 2*x+bit = 2*y+bit at h
  omega

private theorem lift_sub {bit : ℕ} {S T : Finset ℕ} (h : T ⊆ child S bit) :
    lift bit T ⊆ S := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (h hu)
  obtain ⟨hwS,hwbit⟩ := Finset.mem_filter.mp hw
  have hr : 2*u+bit = w := by omega
  simpa only [hr] using hwS

private theorem separate_lifts (S T : Finset ℕ) : Disjoint (lift 0 S) (lift 1 T) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hy
  omega

private theorem split_card (S : Finset ℕ) : S.card = (child S 0).card + (child S 1).card := by
  have h : S = lift 0 (child S 0) ∪ lift 1 (child S 1) := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hmem (c : ℕ) (he : x % 2 = c) : x ∈ lift c (child S c) := by
        refine Finset.mem_image.mpr ⟨x / 2,?_,by omega⟩
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩,rfl⟩
      rcases Nat.mod_two_eq_zero_or_one x with he|he
      · exact Finset.mem_union_left _ (hmem 0 he)
      · exact Finset.mem_union_right _ (hmem 1 he)
    · exact Finset.union_subset (lift_sub (Finset.Subset.refl _)) (lift_sub (Finset.Subset.refl _))
  calc
    S.card = (lift 0 (child S 0) ∪ lift 1 (child S 1)).card := congrArg Finset.card h
    _ = _ := by rw [Finset.card_union_of_disjoint (separate_lifts _ _),lift_card,lift_card]

private theorem lift_uniform {S : Finset ℕ} {c : ℕ} (hc : c ≤ 1) (h : Uniform c S) (bit : ℕ) :
    Uniform (1-c) (lift bit S) := by
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have uv : u < v := by omega
  have he : (2*v+bit)-(2*u+bit)=2*(v-u) := by omega
  rw [he,val_mul (by decide) (Nat.sub_pos_of_lt uv).ne',val_two]
  have hpar := h u hu v hv uv
  omega

private theorem join_even {A B : Finset ℕ} (ha : Uniform 1 A) (hb : Uniform 1 B) :
    Uniform 0 (lift 0 A ∪ lift 1 B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact lift_uniform (by decide) ha 0 x hx y hy hxy
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    rw [val_odd (by omega)]
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    rw [val_odd (by omega)]
  · exact lift_uniform (by decide) hb 1 x hx y hy hxy

/-- Two homogeneous subsets, one for each valuation parity, have sizes whose
product is at least the size of the original set. -/
theorem homogeneous_product (k : ℕ) (S : Finset ℕ) (bound : ∀ x ∈ S, x < 2^k) :
    ∃ E ⊆ S, ∃ O ⊆ S, Uniform 0 E ∧ Uniform 1 O ∧ S.card ≤ E.card * O.card := by
  induction k generalizing S with
  | zero =>
    have h (c : ℕ) : Uniform c S := by
      intro x hx y hy hxy
      have hb := bound y hy
      simp only [pow_zero] at hb
      omega
    refine ⟨S,Finset.Subset.refl _,S,Finset.Subset.refl _,h 0,h 1,?_⟩
    by_cases hz : S.card = 0
    · simp [hz]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  | succ k ih =>
    have bh (bit : ℕ) : ∀ x ∈ child S bit, x < 2^k := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hb := bound y (Finset.mem_filter.mp hy).1
      rw [pow_succ] at hb
      omega
    obtain ⟨E₀,e₀,O₀,o₀,he₀,ho₀,hcard₀⟩ := ih (child S 0) (bh 0)
    obtain ⟨E₁,e₁,O₁,o₁,he₁,ho₁,hcard₁⟩ := ih (child S 1) (bh 1)
    obtain ⟨O,hOS,huO,hO₀,hO₁⟩ : ∃ O ⊆ S, Uniform 1 O ∧ E₀.card ≤ O.card ∧ E₁.card ≤ O.card := by
      by_cases h : E₀.card ≤ E₁.card
      · exact ⟨lift 1 E₁,lift_sub e₁,lift_uniform (by decide) he₁ 1,by simpa [lift_card] using h,by simp [lift_card]⟩
      · exact ⟨lift 0 E₀,lift_sub e₀,lift_uniform (by decide) he₀ 0,by simp [lift_card],by simp only [lift_card]; omega⟩
    refine ⟨lift 0 O₀ ∪ lift 1 O₁,Finset.union_subset (lift_sub o₀) (lift_sub o₁),O,hOS,join_even ho₀ ho₁,huO,?_⟩
    rw [split_card S,Finset.card_union_of_disjoint (separate_lifts _ _),lift_card,lift_card,add_mul]
    exact Nat.add_le_add (hcard₀.trans ((Nat.mul_le_mul_right O₀.card hO₀).trans_eq (mul_comm ..)))
      (hcard₁.trans ((Nat.mul_le_mul_right O₁.card hO₁).trans_eq (mul_comm ..)))

/-- Every set of k candidate offsets contains a subset of size at least
the square root of k in which no triple has reduced gap denominator two. -/
theorem large_avoiding_subset (S : Finset ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card^2 ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z →
        (((y-x : ℕ) : ℚ) / ((z-y : ℕ) : ℚ)).den ≠ 2 := by
  let M := S.sup id
  have hb : ∀ x ∈ S, x < 2^M := by
    intro x hx
    have hxM : x ≤ M := Finset.le_sup (f := id) hx
    exact hxM.trans_lt Nat.lt_two_pow_self
  obtain ⟨E,hE,O,hO,eu,ou,h⟩ := homogeneous_product M S hb
  by_cases hc : E.card ≤ O.card
  · refine ⟨O,hO,?_,fun _ hx _ hy _ hz hxy hyz => uniform_avoids ou hx hy hz hxy hyz⟩
    simpa only [pow_two] using h.trans (Nat.mul_le_mul_right _ hc)
  · refine ⟨E,hE,?_,fun _ hx _ hy _ hz hxy hyz => uniform_avoids eu hx hy hz hxy hyz⟩
    simpa only [pow_two] using h.trans (Nat.mul_le_mul_left _ (le_of_not_ge hc))

/-- Even four points cannot have denominator two on every triple.  Of the
four possible triples, the three appearing below already contradict one another. -/
theorem four_point_obstruction {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ ((((a : ℚ)/b).den = 2) ∧ (((b : ℚ)/c).den = 2) ∧
      ((((a+b : ℕ) : ℚ)/c).den = 2)) := by
  rintro ⟨hab,hbc,habc⟩
  obtain ⟨u,hu,he⟩ := odd_multiplier ha hb hab
  obtain ⟨v,hv,hf⟩ := odd_multiplier hb hc hbc
  obtain ⟨w,_,hg⟩ := odd_multiplier (by omega : 0 < a+b) hc habc
  have hscaled : (u*v+2*v)*c = (2*w)*c := by
    calc
      (u*v+2*v)*c = u*(v*c)+2*(v*c) := by ring
      _ = (u*b)*2+2*(b*2) := by rw [hf]; ring
      _ = ((a+b)*2)*2 := by rw [he]; ring
      _ = (2*w)*c := by rw [←hg]; ring
  have heq := Nat.eq_of_mul_eq_mul_right hc hscaled
  have hprod : 2 ∣ u*v := by omega
  exact (Nat.prime_two.dvd_mul.mp hprod).elim hu hv

end GapTupleObstruction

#print axioms GapTupleObstruction.large_avoiding_subset
#print axioms GapTupleObstruction.four_point_obstruction
