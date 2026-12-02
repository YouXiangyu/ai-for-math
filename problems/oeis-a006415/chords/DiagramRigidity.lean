import BlueSupport
import BlueTree
import GapExpansion
import Mathlib.Order.Hom.Set

namespace A006415.ChordProof
open SixSlots Equiv
variable {n : ℕ}

def Separate (p : PositionedPairing n) : Prop :=
  ∀ x ∈ p.val.blue, gap p x ≠ gap p (p.val.partner x)

def kind (p : PositionedPairing n) (x : Dart n) : Edge :=
  (gap p x, if x ∈ p.val.blue then gap p (p.val.partner x) else gap p x)

private theorem mate_twice (p : PositionedPairing n) (x : Dart n) : p.val.partner (p.val.partner x) = x :=
  congrArg (fun (a : Perm (Dart n)) => a x) p.val.invol

private theorem gap_reflect_lt (p : PositionedPairing n) {x y : Dart n} (h : gap p x < gap p y) :
    x < y := lt_of_not_ge (fun h' => (not_le_of_gt h) (gap_monotone p h'))

private theorem kind_red (p : PositionedPairing n) {x : Dart n} (hx : x ∉ p.val.blue) :
    kind p x = (gap p x,gap p x) := by simp [kind,hx]

private theorem kind_blue (p : PositionedPairing n) {x : Dart n} (hx : x ∈ p.val.blue) :
    kind p x = blueType p x := by simp [kind,hx,blueType]

private theorem kind_mate (p : PositionedPairing n) {x : Dart n} (hx : x ∈ p.val.blue) :
    kind p (p.val.partner x) = (kind p x).swap := by
  simp [kind,hx,(p.val.stable x).1 hx,mate_twice]

private theorem blue_of_nondiag (p : PositionedPairing n) {x : Dart n} {i j : Slot}
    (e : kind p x = (i,j)) (hij : i ≠ j) : x ∈ p.val.blue := by
  by_contra h
  rw [kind_red p h] at e
  exact hij ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))

private def kinds (p : PositionedPairing n) (i j : Slot) :=
  Finset.univ.filter fun x => kind p x = (i,j)

private theorem kindCount_diag (p : PositionedPairing n) (sep : Separate p) (i : Slot) :
    (kinds p i i).card = 1 := by
  have single : kinds p i i = {redPos p i} := by
    ext x
    simp only [kinds,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro e
      have hn : x ∉ p.val.blue := by
        intro hx
        rw [kind_blue p hx] at e
        exact sep x hx ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
      obtain ⟨j,rfl⟩ := (redPos_range p x).2 hn
      have hj : j = i := by simpa [kind,gap_redPos] using congrArg Prod.fst e
      rw [hj]
    · rintro rfl; simp [kind,redPos_red,gap_redPos]
  rw [single,Finset.card_singleton]

private theorem kindCount_up (p : PositionedPairing n) {i j : Slot} (hij : i < j) :
    kinds p i j = blueFiber p (i,j) := by
  ext x
  simp only [kinds,Finset.mem_filter,Finset.mem_univ,true_and,blueFiber,blueReps,Audit.smallEnds]
  constructor
  · intro e
    have hx := blue_of_nondiag p e hij.ne
    rw [kind_blue p hx] at e
    have h1 : gap p x = i := congrArg Prod.fst e
    have h2 : gap p (p.val.partner x) = j := congrArg Prod.snd e
    exact ⟨⟨hx,gap_reflect_lt p (by simpa only [h1,h2] using hij)⟩,e⟩
  · rintro ⟨⟨hx,_⟩,e⟩
    exact (kind_blue p hx).trans e

private theorem kindCount_reverse (p : PositionedPairing n) {i j : Slot} (hij : i ≠ j) :
    (kinds p i j).card = (kinds p j i).card := by
  have flip (u v : Slot) (huv : u ≠ v) (x : Dart n) (hx : x ∈ kinds p u v) :
      p.val.partner x ∈ kinds p v u := by
    have he := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(kind_mate p (blue_of_nondiag p he huv)).trans (congrArg Prod.swap he)⟩
  exact Finset.card_bij' (fun x _ => p.val.partner x) (fun x _ => p.val.partner x)
    (flip i j hij) (flip j i hij.symm) (fun x _ => mate_twice _ _) (fun x _ => mate_twice _ _)

theorem kind_histogram (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (hc : blueMultiplicity p = blueMultiplicity q) (i j : Slot) :
    (kinds p i j).card = (kinds q i j).card := by
  rcases lt_trichotomy i j with h|h|h
  · rw [kindCount_up _ h,kindCount_up _ h]
    exact congrFun hc (i,j)
  · subst j; rw [kindCount_diag p sp,kindCount_diag q sq]
  · rw [kindCount_reverse p h.ne.symm,kindCount_reverse q h.ne.symm,kindCount_up _ h,kindCount_up _ h]
    exact congrFun hc (j,i)

private theorem block_across :
    ∀ g h a b : Slot, g < h → block g a < block h b := by decide

private theorem block_bad :
    ∀ g a b : Slot, a ≠ g → b ≠ g → block g b < block g a →
      (g < a ∧ a < b) ∨ (a < b ∧ b < g) ∨ (b < g ∧ g < a) := by decide

private theorem self_block_min : ∀ g a : Slot, block g g ≤ block g a := by decide

def blockLabel (p : PositionedPairing n) (x : Dart n) := block (kind p x).1 (kind p x).2

theorem blockLabel_monotone (p : PositionedPairing n) (sep : Separate p)
    (plan : Audit.BluePlanar p.val.partner p.val.blue) : Monotone (blockLabel p) := by
  intro x y hxy
  obtain hxy | rfl := lt_or_eq_of_le hxy
  case inr => rfl
  have hgap := gap_monotone p hxy.le
  obtain hgap | hg := lt_or_eq_of_le hgap
  · exact (block_across _ _ _ _ hgap).le
  by_cases hx : x ∈ p.val.blue
  · by_cases hy : y ∈ p.val.blue
    · by_contra h
      have h' := lt_of_not_ge h
      simp only [blockLabel,kind,hx,hy,if_true,hg] at h'
      have ha := (sep x hx).symm
      rw [hg] at ha
      rcases block_bad _ _ _ ha (sep y hy).symm h' with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
      all_goals
        have A := gap_reflect_lt p h1
        have B := gap_reflect_lt p h2
        have nc := plan x hx y hy
        simp only [Audit.Alternates,Audit.Between] at nc
        change x.val < y.val at hxy
        change _ < _ at A B
      · exact (by change y.val < (p.val.partner x).val at A
                  change (p.val.partner x).val < (p.val.partner y).val at B
                  omega)
      · have T : p.val.partner y < x := gap_reflect_lt p (hg ▸ h2)
        change (p.val.partner x).val < (p.val.partner y).val at A
        change (p.val.partner y).val < x.val at T
        omega
      · have T : p.val.partner y < x := gap_reflect_lt p (hg ▸ h1)
        change (p.val.partner y).val < x.val at T
        change y.val < (p.val.partner x).val at B
        omega
    · obtain ⟨i,rfl⟩ := (redPos_range p y).2 hy
      rw [gap_redPos] at hg
      have impossible := redPos_gap_le p x
      rw [hg] at impossible
      exact False.elim (not_lt_of_ge impossible hxy)
  · change block _ _ ≤ block _ _
    simp only [kind,hx,if_false,hg]
    apply self_block_min

private theorem threshold_counts (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (hc : blueMultiplicity p = blueMultiplicity q) (t : ℕ) :
    (Finset.univ.filter (fun x => blockLabel p x ≤ t)).card =
      (Finset.univ.filter (fun x => blockLabel q x ≤ t)).card := by
  let T := Finset.univ.filter (fun e : Edge => block e.1 e.2 ≤ t)
  have H (d : PositionedPairing n) : (Finset.univ.filter (fun x => blockLabel d x ≤ t)).card =
      ∑ e ∈ T, (kinds d e.1 e.2).card := by
    calc
      _ = (Finset.univ.filter (fun x => kind d x ∈ T)).card := by
        congr 1
        ext x
        constructor
        · intro hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩⟩
        · intro hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
      _ = _ := by
        rw [← Finset.sum_card_fiberwise_eq_card_filter]
        apply Finset.sum_congr rfl
        rintro ⟨i,j⟩ _
        congr 1
  rw [H p,H q]
  exact Finset.sum_congr rfl (fun e _ => kind_histogram _ _ sp sq hc _ _)

private theorem monotone_counts_unique {X : Type} [Fintype X] [LinearOrder X] (f g : X → ℕ)
    (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ t, (Finset.univ.filter (f · ≤ t)).card = (Finset.univ.filter (g · ≤ t)).card) :
    f = g := by
  classical
  have never (u v : X → ℕ) (hu : Monotone u) (hv : Monotone v)
      (h : ∀ t, (Finset.univ.filter (u · ≤ t)).card = (Finset.univ.filter (v · ≤ t)).card)
      (x : X) : ¬ u x < v x := by
    intro hlt
    let U := Finset.univ.filter (u · ≤ u x)
    let V := Finset.univ.filter (v · ≤ u x)
    have sub : V ⊆ U := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have hyx : y < x := lt_of_not_ge (fun hxy => (not_le_of_gt hlt) ((hv hxy).trans hy'))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu hyx.le⟩
    have ne : V ≠ U := by
      intro eq
      have hx : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
      rw [← eq] at hx
      exact (not_le_of_gt hlt) (Finset.mem_filter.mp hx).2
    have short := Finset.card_lt_card (lt_of_le_of_ne sub ne)
    exact (ne_of_lt short) (h (u x)).symm
  funext x
  exact le_antisymm (le_of_not_gt (never g f hg hf (fun t => (hc t).symm) x))
    (le_of_not_gt (never f g hf hg hc x))

private theorem block_distinct : ∀ i j k l : Slot,
    block i j = block k l → i = k ∧ j = l := by decide

theorem kind_eq_of_counts (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (pp : Audit.BluePlanar p.val.partner p.val.blue) (pq : Audit.BluePlanar q.val.partner q.val.blue)
    (hc : blueMultiplicity p = blueMultiplicity q) : kind p = kind q := by
  have he := monotone_counts_unique _ _ (blockLabel_monotone p sp pp) (blockLabel_monotone q sq pq)
    (threshold_counts p q sp sq hc)
  funext x
  obtain ⟨h1,h2⟩ := block_distinct _ _ _ _ (congrFun he x)
  exact Prod.ext h1 h2

private theorem blue_of_kind (p : PositionedPairing n) (sp : Separate p) (x : Dart n) :
    x ∈ p.val.blue ↔ (kind p x).1 ≠ (kind p x).2 := by
  by_cases hx : x ∈ p.val.blue
  · simp [kind,hx,sp x hx]
  · simp [kind,hx]

private theorem redPos_of_kind (p : PositionedPairing n) (sp : Separate p) (i : Slot) (x : Dart n) :
    kind p x = (i,i) ↔ x = redPos p i := by
  constructor
  · intro h
    have hr : x ∉ p.val.blue := fun hb => ((blue_of_kind p sp x).1 hb)
      ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    obtain ⟨j,rfl⟩ := (redPos_range p x).2 hr
    have hj : j = i := by simpa [kind,gap_redPos] using congrArg Prod.fst h
    rw [hj]
  · rintro rfl; simp [kind,redPos_red,gap_redPos]

private theorem parallel_reversed (p : PositionedPairing n) (plan : Audit.BluePlanar p.val.partner p.val.blue)
    {i j : Slot} (hij : i ≠ j) {x y : Dart n} (hxy : x < y)
    (hx : kind p x = (i,j)) (hy : kind p y = (i,j)) : p.val.partner y < p.val.partner x := by
  have hxB := blue_of_nondiag p hx hij
  have hyB := blue_of_nondiag p hy hij
  have nc := plan x hxB y hyB
  rw [kind_blue p hxB] at hx
  rw [kind_blue p hyB] at hy
  have x1 : gap p x = i := congrArg Prod.fst hx
  have x2 : gap p (p.val.partner x) = j := congrArg Prod.snd hx
  have y1 : gap p y = i := congrArg Prod.fst hy
  have y2 : gap p (p.val.partner y) = j := congrArg Prod.snd hy
  have ne : p.val.partner x ≠ p.val.partner y := p.val.partner.injective.ne hxy.ne
  by_contra h
  have hmate : p.val.partner x < p.val.partner y := lt_of_le_of_ne (le_of_not_gt h) ne
  change (p.val.partner x).val < (p.val.partner y).val at hmate
  change x.val < y.val at hxy
  simp only [Audit.Alternates,Audit.Between] at nc
  rcases lt_or_gt_of_ne hij with hij|hij
  · have a : y < p.val.partner x := gap_reflect_lt p (by simpa only [y1,x2] using hij)
    change y.val < (p.val.partner x).val at a
    omega
  · have a : p.val.partner y < x := gap_reflect_lt p (by simpa only [y2,x1] using hij)
    change (p.val.partner y).val < x.val at a
    omega

private noncomputable def reversedIso (p : PositionedPairing n) (plan : Audit.BluePlanar p.val.partner p.val.blue)
    (f : Dart n → Edge) (hf : kind p = f) (i j : Slot) (hij : i ≠ j) :
    {x : Dart n // f x = (i,j)} ≃o ({x : Dart n // f x = (j,i)})ᵒᵈ := by
  have flip (u v : Slot) (huv : u ≠ v) {x : Dart n} (h : f x = (u,v)) :
      f (p.val.partner x) = (v,u) := by
    rw [← hf] at h ⊢
    exact (kind_mate p (blue_of_nondiag p h huv)).trans (congrArg Prod.swap h)
  let e : {x : Dart n // f x = (i,j)} ≃ ({x : Dart n // f x = (j,i)})ᵒᵈ := {
    toFun := fun x => ⟨p.val.partner x.val,flip _ _ hij x.property⟩
    invFun := fun x => ⟨p.val.partner x.val,flip _ _ hij.symm x.property⟩
    left_inv := fun x => Subtype.ext (mate_twice _ _)
    right_inv := fun x => Subtype.ext (mate_twice _ _) }
  have mono : StrictMono e := by
    intro x y hxy
    exact parallel_reversed p plan hij hxy (hf ▸ x.property) (hf ▸ y.property)
  exact mono.orderIsoOfSurjective _ e.surjective

/-- The complete colored diagram is determined by its listed red partners and
the multiplicity of each blue gap pair. -/
theorem pairing_rigid (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (pp : Audit.BluePlanar p.val.partner p.val.blue) (pq : Audit.BluePlanar q.val.partner q.val.blue)
    (hr : redMate p = redMate q) (hc : blueMultiplicity p = blueMultiplicity q) : p.val = q.val := by
  have hf := kind_eq_of_counts p q sp sq pp pq hc
  have hB : p.val.blue = q.val.blue := by
    ext x
    rw [blue_of_kind p sp, blue_of_kind q sq,hf]
  have hR (i : Slot) : redPos p i = redPos q i := by
    apply (redPos_of_kind q sq i _).1
    rw [← hf]
    exact (redPos_of_kind p sp i _).2 rfl
  have hP : p.val.partner = q.val.partner := by
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ p.val.blue
    · let i := (kind p x).1
      let j := (kind p x).2
      have hij : i ≠ j := (blue_of_kind p sp x).1 hx
      let f1 := reversedIso p pp (kind p) rfl i j hij
      let f2 := reversedIso q pq (kind p) hf.symm i j hij
      have ee : f1 = f2 := Subsingleton.elim _ _
      exact congrArg (fun e : {z : Dart n // kind p z = (i,j)} ≃o ({z : Dart n // kind p z = (j,i)})ᵒᵈ =>
        (e ⟨x,rfl⟩).val) ee
    · obtain ⟨i,rfl⟩ := (redPos_range p x).2 hx
      rw [← redPos_mate,hR i,← redPos_mate,hr,hR]
  cases p with | mk p pf pm pr =>
    cases q with | mk q qf qm qr =>
      cases p; cases q
      simpa using And.intro hP hB

#print axioms pairing_rigid
end A006415.ChordProof
