import BlueTree
import RedProjection
import SixSlots

namespace A006415.ChordProof
open Equiv A006415.Audit A006415.SixSlots
variable {n : ℕ}

/-- Endpoint order is strict on blue darts and weak at a red boundary. -/
theorem red_before_blue (d : PositionedPairing n) (i : Slot) {x : Dart n}
    (hx : x ∈ d.val.blue) : redPos d i < x ↔ i ≤ gap d x := by
  rw [← redPos_le_iff]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun e => redPos_red d i (e ▸ hx))⟩

theorem blue_before_red (d : PositionedPairing n) (i : Slot) (x : Dart n) :
    x < redPos d i ↔ gap d x < i := by
  simpa [not_le] using not_congr (redPos_le_iff d i x)

theorem alternate_one_side {p q u v : ℕ} (hu : u≠p) (hu' : u≠q)
    (hv : v≠p) (hv' : v≠q) :
    Alternates p q u v ↔ (Between p q u ↔ ¬Between p q v) := by
  unfold Alternates Between; omega

theorem sorted_cross_iff {p q u v : Slot} (hp : p<q) (hu : u<v) :
    cross (p,q) (u,v) = true ↔ Alternates p.val q.val u.val v.val := by
  change (decide (p<u) && decide (u<q) && decide (q<v) ||
    decide (u<p) && decide (p<v) && decide (v<q)) = true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold Alternates Between
  simp only [Fin.lt_def] at *
  omega

theorem blue_red_iff_meets (d : PositionedPairing n) {x y : Dart n}
    (hx : x∈d.val.blue) (hy : y∈d.val.blue) (xy : x≤y) (i j : Slot) :
    Alternates x.val y.val (redPos d i).val (redPos d j).val ↔
      meets (i,j) (gap d x,gap d y) = true := by
  have distinct (z : Dart n) (hz : z∈d.val.blue) (t : Slot) :
      (redPos d t).val ≠ z.val := fun e => redPos_red d t (Fin.ext e ▸ hz)
  rw [alternate_one_side (distinct x hx i) (distinct y hy i) (distinct x hx j) (distinct y hy j)]
  have inside (t : Slot) : Between x.val y.val (redPos d t).val ↔
      gap d x < t ∧ t ≤ gap d y := by
    have a := blue_before_red d t x
    have b := red_before_blue d t hy
    change x.val < (redPos d t).val ↔ _ at a
    change (redPos d t).val < y.val ↔ _ at b
    change x.val ≤ y.val at xy
    unfold Between
    constructor
    · rintro (⟨p,q⟩|⟨p,q⟩)
      · exact ⟨a.1 p,b.1 q⟩
      · omega
    · rintro ⟨p,q⟩; exact .inl ⟨a.2 p,b.2 q⟩
  rw [inside,inside]
  by_cases a : gap d x < i <;> by_cases b : i ≤ gap d y <;>
    by_cases c : gap d x < j <;> by_cases e : j ≤ gap d y <;> simp [meets,a,b,c,e]

theorem red_red_iff_cross (d : PositionedPairing n) {i j k l : Slot}
    (ij : i<j) (kl : k<l) :
    Alternates (redPos d i).val (redPos d j).val (redPos d k).val (redPos d l).val ↔
      cross (i,j) (k,l) = true := by
  rw [sorted_cross_iff ij kl]
  unfold Alternates Between
  simp only [← Fin.lt_def,(redPos_strict d).lt_iff_lt]

theorem coarse_cross_forces_cross (d : PositionedPairing n)
    {x y p q : Dart n}
    (h : cross (gap d x,gap d y) (gap d p,gap d q)=true) :
    Alternates x.val y.val p.val q.val := by
  have strict (s t : Dart n) (h : gap d s < gap d t) : s<t :=
    lt_of_not_ge (fun H => (not_le_of_gt h) (gap_monotone d H))
  simp only [cross,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Alternates Between
  rcases h with ⟨⟨l,m⟩,h⟩|⟨⟨l,m⟩,h⟩
  · have l := strict _ _ l; have m := strict _ _ m; have h := strict _ _ h
    simp only [Fin.lt_def] at l m h; omega
  · have l := strict _ _ l; have m := strict _ _ m; have h := strict _ _ h
    simp only [Fin.lt_def] at l m h; omega

theorem equivGen_closed {α : Type*} {E : α → α → Prop} {P : α → Prop}
    (he : ∀ u v, E u v → (P u ↔ P v)) {x y : α}
    (h : Relation.EqvGen E x y) : P x ↔ P y := by
  induction h with
  | rel x y h => exact he x y h
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

private theorem meets_same_gap : ∀ i j k : Slot, meets (i,j) (k,k)=false := by decide

/-- An equal-gap blue chord would be an isolated vertex in the crossing
graph, since planar blue chords have no blue neighbors. -/
theorem distinct_blue_gaps (d : PositionedPairing n)
    (plan : BluePlanar d.val.partner d.val.blue)
    (conn : ChordConnected (N:=2*(n+2)+1) d.val.partner)
    {x : Dart n} (hx : x∈d.val.blue) : gap d x ≠ gap d (d.val.partner x) := by
  let a := d.val.partner
  have inv (z : Dart n) : a (a z)=z := congrArg (fun (p : Perm (Dart n)) => p z) d.val.invol
  have axb : a x∈d.val.blue := (d.val.stable x).1 hx
  intro equal
  have no_blue (z : Dart n) (zt : z∈d.val.blue) (gz : gap d z = gap d (a z)) :
      ∀ y, ¬ Cross (N:=2*(n+2)+1) a z y := by
    intro y
    by_cases yt : y∈d.val.blue
    · exact plan z zt y yt
    obtain ⟨i,rfl⟩ := (redPos_range d y).2 yt
    change ¬ Alternates z.val (a z).val (redPos d i).val (a (redPos d i)).val
    rw [show a (redPos d i)=redPos d (redMate d i) from (redPos_mate d i).symm]
    by_cases zlt : z ≤ a z
    · intro hc
      have m := (blue_red_iff_meets d zt ((d.val.stable z).1 zt) zlt i (redMate d i)).1 hc
      change meets (i,redMate d i) (gap d z,gap d (a z))=true at m
      rw [gz,meets_same_gap] at m
      contradiction
    · intro hc
      have alt := alternates_swap_left hc
      have m := (blue_red_iff_meets d ((d.val.stable z).1 zt) zt (le_of_not_ge zlt)
        i (redMate d i)).1 alt
      rw [← gz,meets_same_gap] at m
      contradiction
  let S := fun z => z=x ∨ z=a x
  have none (z : Dart n) (h : S z) : ∀ y, ¬ Cross (N:=2*(n+2)+1) a z y := by
    rcases h with eq|eq
    · subst z; exact no_blue x hx equal
    · subst z; exact no_blue (a x) axb (by rw [inv]; exact equal.symm)
  have he (u v : Dart n) (e : Bond (N:=2*(n+2)+1) a u v) : S u ↔ S v := by
    rcases e with eq|hc
    · subst v
      unfold S
      have ax : a u = x ↔ u = a x :=
        ⟨fun h => by simpa [inv] using congrArg a h, fun h => h ▸ inv x⟩
      rw [ax,a.injective.eq_iff]
      exact or_comm
    · exact ⟨fun hu => (none u hu v hc).elim,fun hv => (none v hv u ⟨hc.2,hc.1⟩).elim⟩
  have h0 := (equivGen_closed he (conn x 0)).1 (show S x from .inl rfl)
  rcases h0 with zz | zz
  · exact d.rootRed (zz ▸ hx)
  · exact d.rootRed (zz ▸ axb)

#print axioms distinct_blue_gaps
end A006415.ChordProof
