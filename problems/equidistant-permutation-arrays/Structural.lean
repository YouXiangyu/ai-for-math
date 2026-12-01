import OMAStatements.S_arxiv_2611_17855

/-! Structural subcases of the index-one equidistant permutation array problem. -/

namespace IndexOneArrays

open OMA.S_arxiv_2611_17855
open Finset

variable {n : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Number of rows which assign symbol j to column i. -/
def multiplicity (A : Finset (Perm n)) (i j : Fin n) : ℕ :=
  (A.filter fun σ => σ i = j).card

/-- A fixed row has n agreements with itself and precisely one with each other row. -/
theorem row_count (A : Finset (Perm n)) (hA : IsIndexOneArray A)
    {σ : Perm n} (hσ : σ ∈ A) :
    ∑ i, multiplicity A i (σ i) = n + (A.card - 1) := by
  classical
  calc
    ∑ i, multiplicity A i (σ i)
        = ∑ τ ∈ A, ∑ i : Fin n, if τ i = σ i then 1 else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            simp only [multiplicity, Finset.card_filter]
    _ = (∑ τ ∈ A.erase σ, ∑ i : Fin n, if τ i = σ i then 1 else 0) + n := by
            rw [← Finset.sum_erase_add A _ hσ]
            simp
    _ = (A.card - 1) + n := by
            congr 1
            calc
              _ = ∑ _τ ∈ A.erase σ, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro τ hτ
                obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hτ
                simpa only [Finset.card_filter] using hA τ hmem σ hσ hne
              _ = _ := by simp [Finset.card_erase_of_mem hσ]
    _ = _ := Nat.add_comm _ _

/-- A pivot row all of whose multiplicities are at most 1+n/4 suffices. -/
theorem bound_of_low_row (A : Finset (Perm n)) (hA : IsIndexOneArray A)
    {σ : Perm n} (hσ : σ ∈ A)
    (h : ∀ i, 4 * multiplicity A i (σ i) ≤ n + 4) :
    4 * A.card ≤ n ^ 2 + 8 := by
  have hm : ∑ i : Fin n, 4 * multiplicity A i (σ i) ≤ ∑ _i : Fin n, (n + 4) :=
    Finset.sum_le_sum fun i _ => h i
  rw [← Finset.mul_sum, row_count A hA hσ] at hm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm
  have ha := Finset.card_pos.mpr ⟨σ, hσ⟩
  have he : A.card - 1 + 1 = A.card := by omega
  nlinarith

/-- For fixed (i,j), rows in its fibre have different values at every other column. -/
theorem fiber_values_injective (A : Finset (Perm n)) (hA : IsIndexOneArray A)
    (i j t : Fin n) (ht : t ≠ i) :
    Set.InjOn (fun σ : Perm n => σ t) ↑(A.filter fun σ => σ i = j) := by
  classical
  intro σ hσ τ hτ heq
  obtain ⟨hs, his⟩ := Finset.mem_filter.1 hσ
  obtain ⟨htau, hit⟩ := Finset.mem_filter.1 hτ
  by_contra hne
  let B := Finset.univ.filter fun s => σ s = τ s
  have hcard : B.card = 1 := hA σ hs τ htau hne
  have hi : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, his.trans hit.symm⟩
  have ht' : t ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
  rw [hx, Finset.mem_singleton] at hi ht'
  exact ht (ht'.trans hi.symm)

/-- In a family with a constant column, erasing the agreed symbol leaves
pairwise disjoint permutations, so their number is at most n-1. -/
theorem constant_column_bound (A : Finset (Perm n)) (hA : IsIndexOneArray A)
    (i j t : Fin n) (ht : t ≠ i) (hc : ∀ σ ∈ A, σ i = j) : A.card ≤ n-1 := by
  classical
  have hF : A.filter (fun σ => σ i = j) = A := Finset.filter_eq_self.2 hc
  have hinj := fiber_values_injective A hA i j t ht
  rw [hF] at hinj
  have hsub : A.image (fun σ => σ t) ⊆ Finset.univ.erase j := by
    intro y hy
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨fun he => ht (σ.injective (he.trans (hc σ hσ).symm)), Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_image_of_injOn hinj] using hcard

/-- If a row misses a given cell, each row through that cell must meet it
in a distinct column. Both the cell column and the missing symbol's
preimage are forbidden. -/
theorem fiber_bound_of_external (A : Finset (Perm n)) (hA : IsIndexOneArray A)
    (i j : Fin n) {τ : Perm n} (hτ : τ ∈ A) (hmiss : τ i ≠ j) :
    multiplicity A i j ≤ n - 2 := by
  classical
  let B := A.filter fun σ => σ i = j
  have agree : ∀ σ ∈ B, ∃ t, σ t = τ t := by
    intro σ hσ
    obtain ⟨hs, hj⟩ := Finset.mem_filter.1 hσ
    have hne : σ ≠ τ := fun he => hmiss (he ▸ hj)
    have hc := hA σ hs τ hτ hne
    obtain ⟨t,ht⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun t => σ t = τ t).card)
    exact ⟨t, (Finset.mem_filter.1 ht).2⟩
  let col : Perm n → Fin n := fun σ =>
    if h : σ ∈ B then Classical.choose (agree σ h) else i
  have hcol {σ : Perm n} (hs : σ ∈ B) : σ (col σ) = τ (col σ) := by
    simpa [col, hs] using Classical.choose_spec (agree σ hs)
  have hci {σ : Perm n} (hs : σ ∈ B) : col σ ≠ i := by
    intro he
    have h := hcol hs
    rw [he] at h
    exact hmiss (h.symm.trans (Finset.mem_filter.1 hs).2)
  have hpre : τ.symm j ≠ i := by
    intro he
    exact hmiss (by rw [← he, τ.apply_symm_apply])
  let T := (Finset.univ.erase i).erase (τ.symm j)
  have hT : ∀ σ ∈ B, col σ ∈ T := by
    intro σ hσ
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hci hσ, Finset.mem_univ _⟩⟩
    intro he
    have h := hcol hσ
    rw [he, τ.apply_symm_apply] at h
    exact hpre (σ.injective (h.trans (Finset.mem_filter.1 hσ).2.symm))
  have hinj : Set.InjOn col ↑B := by
    intro σ hs ρ hr he
    apply fiber_values_injective A hA i j (col σ) (hci hs) hs hr
    exact (hcol hs).trans (by rw [he]; exact (hcol hr).symm)
  have hb := Finset.card_le_card_of_injOn col hT hinj
  have hp : τ.symm j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.2 ⟨hpre, Finset.mem_univ _⟩
  simpa [T, Finset.card_erase_of_mem hp, Finset.card_erase_of_mem (Finset.mem_univ i),
    multiplicity, B, Nat.sub_sub] using hb

/-- Uniform arrays are those in which every occupied cell has the same multiplicity. -/
def Uniform (A : Finset (Perm n)) (k : ℕ) : Prop :=
  ∀ i j, multiplicity A i j ≠ 0 → multiplicity A i j = k

theorem occupied {A : Finset (Perm n)} {σ : Perm n} (hσ : σ ∈ A) (i : Fin n) :
    multiplicity A i (σ i) ≠ 0 := by
  apply Nat.ne_of_gt
  exact Finset.card_pos.2 ⟨σ, Finset.mem_filter.2 ⟨hσ, rfl⟩⟩

theorem uniform_row_count {A : Finset (Perm n)} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : Uniform A k) {σ : Perm n} (hσ : σ ∈ A) :
    n * k = n + (A.card - 1) := by
  have h := row_count A hA hσ
  have h' : ∀ i, multiplicity A i (σ i) = k := fun i => hU _ _ (occupied hσ i)
  simpa [h'] using h

theorem uniform_dvd_card {A : Finset (Perm n)} {k : ℕ} (hU : Uniform A k)
    (i : Fin n) : k ∣ A.card := by
  have h := Finset.card_eq_sum_card_image (fun σ : Perm n => σ i) A
  rw [h]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hj
  change k ∣ multiplicity A i (σ i)
  rw [hU _ _ (occupied hσ i)]

theorem uniform_dvd_pred {A : Finset (Perm n)} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : Uniform A k) {σ : Perm n} (hσ : σ ∈ A) (hn : 0 < n) :
    k ∣ n - 1 := by
  have hnk := uniform_row_count hA hU hσ
  have hm := Finset.card_pos.2 ⟨σ,hσ⟩
  have heq : n * k = (n-1) + A.card := by omega
  have hd : k ∣ (n-1) + A.card := heq ▸ dvd_mul_left k n
  exact (Nat.dvd_add_iff_left (uniform_dvd_card hU ⟨0,hn⟩)).2 hd

theorem uniform_fiber_cap {A : Finset (Perm n)} (hA : IsIndexOneArray A) {k : ℕ}
    (hU : Uniform A k) {σ : Perm n} (hσ : σ ∈ A) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    k ≤ n-2 := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  have hki := hU i (σ i) (occupied hσ i)
  have hnk := uniform_row_count hA hU hσ
  have hm := Finset.card_pos.2 ⟨σ, hσ⟩
  have hlt : k < A.card := by
    have hn' : 0 < (n-1) * (k-1) := Nat.mul_pos (by omega) (by omega)
    have en : n-1+1=n := by omega
    have ek : k-1+1=k := by omega
    have eA : A.card-1+1=A.card := by omega
    nlinarith
  obtain ⟨τ,hτ,hmiss⟩ : ∃ τ ∈ A, τ i ≠ σ i := by
    by_contra! h
    have hf : A.filter (fun τ => τ i = σ i) = A := Finset.filter_eq_self.2 h
    unfold multiplicity at hki
    rw [hf] at hki
    omega
  rw [← hki]
  exact fiber_bound_of_external A hA i (σ i) hτ hmiss

/-- For uniform arrays, a counterexample needs (n-1)/k equal to two or three.
This isolates the only two possible high-multiplicity regimes. -/
theorem uniform_counterexample_parameters {A : Finset (Perm n)}
    (hA : IsIndexOneArray A) (hn : 3 ≤ n) {k : ℕ} (hU : Uniform A k)
    (hbad : n^2 + 8 < 4 * A.card) :
    n-1 = 2*k ∨ n-1 = 3*k := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨σ,hσ⟩ := hne
  have hkpos : 0 < k := by
    let i : Fin n := ⟨0, by omega⟩
    have h := hU i (σ i) (occupied hσ i)
    have := occupied hσ i
    omega
  have hlarge : n + 4 < 4*k := by
    by_contra! h
    have hb := bound_of_low_row A hA hσ (fun i => (hU _ _ (occupied hσ i)) ▸ h)
    omega
  have hk : 2 ≤ k := by omega
  have hcap := uniform_fiber_cap hA hU hσ hn hk
  obtain ⟨t, ht⟩ := uniform_dvd_pred hA hU hσ (by omega)
  have ht2 : 2 ≤ t := by
    by_contra! hs
    interval_cases t <;> simp_all <;> omega
  have ht4 : t < 4 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left k h
    omega
  have : t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl <;> omega

/-- If n-1 is coprime to 6, every uniform array
satisfies Conjecture 2.15. -/
theorem uniform_bound_of_coprime_six {A : Finset (Perm n)}
    (hA : IsIndexOneArray A) (hn : 3 ≤ n) {k : ℕ} (hU : Uniform A k)
    (hc : (n-1).Coprime 6) : 4 * A.card ≤ n^2 + 8 := by
  by_contra! h
  rcases uniform_counterexample_parameters hA hn hU h with h2|h3
  · have hd : 2 ∣ Nat.gcd (n-1) 6 := Nat.dvd_gcd ⟨k, h2⟩ (by decide)
    rw [hc] at hd
    norm_num at hd
  · have hd : 3 ∣ Nat.gcd (n-1) 6 := Nat.dvd_gcd ⟨k, h3⟩ (by decide)
    rw [hc] at hd
    norm_num at hd

end IndexOneArrays

#print axioms IndexOneArrays.row_count
#print axioms IndexOneArrays.bound_of_low_row
#print axioms IndexOneArrays.constant_column_bound
#print axioms IndexOneArrays.fiber_bound_of_external
#print axioms IndexOneArrays.uniform_counterexample_parameters
#print axioms IndexOneArrays.uniform_bound_of_coprime_six
