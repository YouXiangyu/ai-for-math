import OMAStatements.S_arxiv_2611_17855

/-! Burnside's orbit-counting lemma gives a sharp linear bound on coset arrays. -/
namespace IndexOneGroups
open OMA.S_arxiv_2611_17855

/-- A left coset of a permutation group, viewed as a finite array of rows. -/
noncomputable def cosetRows {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (e : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  (Set.toFinite (H : Set (Equiv.Perm (Fin n)))).toFinset.image (fun g => e * g)

theorem coset_dvd_pred {n : ℕ} (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (e : Equiv.Perm (Fin n)) (hA : IsIndexOneArray (cosetRows H e)) :
    (cosetRows H e).card ∣ n - 1 := by
  classical
  let : Fintype H := Fintype.ofFinite _
  let : (g : H) → Fintype (MulAction.fixedBy (Fin n) g) := fun _ => Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel H (Fin n))) := Fintype.ofFinite _
  have hmem (g : H) : e * (g : Equiv.Perm (Fin n)) ∈ cosetRows H e :=
    Finset.mem_image.2 ⟨g, (Set.Finite.mem_toFinset _).2 g.property, rfl⟩
  have hfixed (g : H) : Fintype.card (MulAction.fixedBy (Fin n) g) =
      (Finset.univ.filter fun i : Fin n => (g : Equiv.Perm (Fin n)) i = i).card := by
    apply Fintype.card_of_finset'
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy]
    rfl
  have hone (g : H) (hg : g ≠ 1) : Fintype.card (MulAction.fixedBy (Fin n) g) = 1 := by
    rw [hfixed]
    have hne : e * (g : Equiv.Perm (Fin n)) ≠ e * ((1 : H) : Equiv.Perm (Fin n)) :=
      fun hh => hg (Subtype.ext (mul_left_cancel hh))
    simpa only [Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq, OneMemClass.coe_one,
      Equiv.Perm.one_apply] using hA _ (hmem g) _ (hmem 1) hne
  have hidentity : Fintype.card (MulAction.fixedBy (Fin n) (1 : H)) = n := by
    rw [hfixed]
    simp
  have hBurnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (Fin n)
  have hsum : ∑ g : H, Fintype.card (MulAction.fixedBy (Fin n) g) =
      Fintype.card H - 1 + n := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (1 : H)), hidentity]
    congr 1
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset H).erase 1, (1 : ℕ) :=
        Finset.sum_congr rfl (fun g hg => hone g (Finset.mem_erase.1 hg).1)
      _ = _ := by simp
  have hc : (cosetRows H e).card = Fintype.card H := by
    unfold cosetRows
    rw [Finset.card_image_of_injective _ (mul_right_injective e)]
    symm
    exact Fintype.card_of_finset' _ (fun _ => Set.Finite.mem_toFinset _)
  rw [hc]
  have hpos := Fintype.card_pos (α := H)
  have hd : Fintype.card H ∣ (n-1) + Fintype.card H := by
    have he : (n-1) + Fintype.card H = Fintype.card H - 1 + n := by omega
    rw [he, ← hsum, hBurnside]
    exact dvd_mul_left _ _
  exact (Nat.dvd_add_iff_left (dvd_refl (Fintype.card H))).2 hd

/-- Any index-one coset has at most n-1 rows for n≥2. -/
theorem coset_bound {n : ℕ} (hn : 2 ≤ n) (H : Subgroup (Equiv.Perm (Fin n)))
    (e : Equiv.Perm (Fin n)) (hA : IsIndexOneArray (cosetRows H e)) :
    (cosetRows H e).card ≤ n - 1 :=
  Nat.le_of_dvd (by omega) (coset_dvd_pred (by omega) H e hA)

end IndexOneGroups
#print axioms IndexOneGroups.coset_bound
