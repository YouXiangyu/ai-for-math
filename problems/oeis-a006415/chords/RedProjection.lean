import Canonical
import Mathlib.Data.Finset.Sort

namespace A006415.ChordProof
open Equiv Equiv.Perm

variable {n : ℕ}

/-- A numbered colored pairing with the numerical boundary data. Neither face
number, nonseparability, nor the tree condition is required. -/
structure PositionedPairing (n : ℕ) where
  val : ColoredPairing n
  free : ∀ x, val.partner x ≠ x
  blueCard : val.blue.card = 2*n
  rootRed : (0 : Dart n) ∉ val.blue

def RedDiagrams.positioned (d : RedDiagrams n) : PositionedPairing n :=
  ⟨d.val, d.property.1.2.1, d.property.1.2.2.2.2.2.2.2.1, d.property.2⟩

instance : Coe (RedDiagrams n) (PositionedPairing n) := ⟨RedDiagrams.positioned⟩

def redPositions (d : PositionedPairing n) : Finset (Dart n) := d.val.blueᶜ

theorem redPositions_card (d : PositionedPairing n) : (redPositions d).card = 6 := by
  have h : d.val.blue.card = 2*n := d.blueCard
  simp [redPositions, Finset.card_compl, Fintype.card_fin, h, Dart]
  omega

def redOrder (d : PositionedPairing n) : Fin 6 ≃o (redPositions d) :=
  (redPositions d).orderIsoOfFin (redPositions_card d)

def redPos (d : PositionedPairing n) (i : Fin 6) : Dart n := (redOrder d i).val

theorem redPos_red (d : PositionedPairing n) (i : Fin 6) : redPos d i ∉ d.val.blue :=
  Finset.mem_compl.mp (redOrder d i).property

theorem redPos_strict (d : PositionedPairing n) : StrictMono (redPos d) :=
  (redOrder d).strictMono

theorem redPos_zero (d : PositionedPairing n) : redPos d 0 = 0 := by
  let z : redPositions d := ⟨0,Finset.mem_compl.mpr d.rootRed⟩
  obtain ⟨j,hj⟩ := (redOrder d).surjective z
  have hz : redPos d j = 0 := congrArg Subtype.val hj
  have h := (redPos_strict d).monotone (Fin.zero_le j)
  exact le_antisymm (hz ▸ h) (Fin.zero_le _)

theorem redPos_range (d : PositionedPairing n) (x : Dart n) :
    (∃ i, redPos d i = x) ↔ x ∉ d.val.blue := by
  constructor
  · rintro ⟨i,rfl⟩; exact redPos_red _ _
  · intro h
    obtain ⟨i,hi⟩ := (redOrder d).surjective ⟨x,Finset.mem_compl.mpr h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- Red endpoint i precedes gap i. The definition also assigns that red
endpoint itself to its own gap, making inequalities uniform. -/
def gap (d : PositionedPairing n) (x : Dart n) : Fin 6 :=
  (Finset.univ.filter fun i => redPos d i ≤ x).max' ⟨0, by simp [redPos_zero]⟩

theorem redPos_gap_le (d : PositionedPairing n) (x : Dart n) : redPos d (gap d x) ≤ x := by
  unfold gap
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun i => redPos d i ≤ x) _)).2

theorem redPos_le_iff (d : PositionedPairing n) (i : Fin 6) (x : Dart n) :
    redPos d i ≤ x ↔ i ≤ gap d x := by
  constructor
  · intro h
    exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact fun h => ((redPos_strict d).monotone h).trans (redPos_gap_le d x)

theorem gap_redPos (d : PositionedPairing n) (i : Fin 6) : gap d (redPos d i) = i :=
  le_antisymm ((redPos_strict d).le_iff_le.mp (redPos_gap_le d _))
    ((redPos_le_iff d _ _).mp le_rfl)

theorem gap_monotone (d : PositionedPairing n) : Monotone (gap d) :=
  fun _ _ h => (redPos_le_iff d _ _).mp ((redPos_gap_le d _).trans h)

private theorem red_stable (d : PositionedPairing n) {x : Dart n} (hx : x ∉ d.val.blue) :
    d.val.partner x ∈ redPositions d := Finset.mem_compl.mpr (fun h => hx ((d.val.stable x).2 h))

def redMate (d : PositionedPairing n) (i : Fin 6) : Fin 6 :=
  (redOrder d).symm ⟨d.val.partner (redPos d i),red_stable d (redPos_red d i)⟩

theorem redPos_mate (d : PositionedPairing n) (i : Fin 6) :
    redPos d (redMate d i) = d.val.partner (redPos d i) :=
  congrArg Subtype.val ((redOrder d).apply_symm_apply _)

theorem redMate_involutive (d : PositionedPairing n) : Function.Involutive (redMate d) := by
  intro i
  apply (redPos_strict d).injective
  rw [redPos_mate, redPos_mate]
  exact congrArg (fun (p : Perm (Dart n)) => p (redPos d i)) d.val.invol

theorem redMate_ne (d : PositionedPairing n) (i : Fin 6) : redMate d i ≠ i := by
  intro h
  have hm := redPos_mate d i
  rw [h] at hm
  exact d.free _ hm.symm

def redPerm (d : PositionedPairing n) : Perm (Fin 6) := (redMate_involutive d).toPerm _

def reducedFace (d : PositionedPairing n) : Perm (Fin 6) := finRotate 6 * redPerm d

def face (d : PositionedPairing n) : Perm (Dart n) := d.val.decode.rotation * d.val.partner

theorem face_blue (d : PositionedPairing n) {x : Dart n} (hx : x ∈ d.val.blue) :
    face d x = clockwise n x := by
  have hh : d.val.partner (d.val.partner x) = x :=
    congrArg (fun (p : Perm (Dart n)) => p x) d.val.invol
  change clockwise n (if d.val.partner x ∈ d.val.blue then d.val.partner (d.val.partner x) else d.val.partner x) = _
  simp [(d.val.stable x).1 hx,hh]

theorem face_at_red (d : PositionedPairing n) (i : Fin 6) :
    face d (redPos d i) = clockwise n (redPos d (redMate d i)) := by
  rw [redPos_mate]
  change clockwise n (if d.val.partner (redPos d i) ∈ d.val.blue then _ else _) = _
  rw [if_neg (Finset.mem_compl.mp (red_stable d (redPos_red d i)))]

/-- First red slot reached from x by going clockwise, counting x itself. -/
def nextRed (d : PositionedPairing n) (x : Dart n) : Fin 6 :=
  if x ∈ d.val.blue then finRotate 6 (gap d x) else gap d x

theorem nextRed_redPos (d : PositionedPairing n) (i : Fin 6) : nextRed d (redPos d i) = i := by
  simp [nextRed, redPos_red, gap_redPos]

private theorem clockwise_val (x : Dart n) :
    (clockwise n x).val = (x.val+1) % (2*(n+3)) := by
  rw [finRotate_apply, Fin.val_add]
  have h : (1 : Dart n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2*(n+3))
  rw [h]

theorem nextRed_clockwise (d : PositionedPairing n) (x : Dart n) :
    nextRed d (clockwise n x) = finRotate 6 (gap d x) := by
  generalize hy : clockwise n x = y
  have hv := clockwise_val x
  rw [hy] at hv
  by_cases hsmall : x.val+1 < 2*(n+3)
  · rw [Nat.mod_eq_of_lt hsmall] at hv
    have hxy : x < y := (show x.val < y.val by omega)
    by_cases blue : y ∈ d.val.blue
    · have hlt : redPos d (gap d y) < y := lt_of_le_of_ne (redPos_gap_le _ _) (by
        intro he; exact redPos_red d _ (he ▸ blue))
      have hle : redPos d (gap d y) ≤ x := (show (redPos d (gap d y)).val ≤ x.val by
        change (redPos d (gap d y)).val < y.val at hlt; omega)
      have eq := le_antisymm ((redPos_le_iff _ _ _).mp hle) (gap_monotone d hxy.le)
      simp [nextRed,blue,eq]
    · obtain ⟨j,hj⟩ := (redPos_range _ _).2 blue
      have hgj : gap d x < j := lt_of_not_ge (fun h =>
        (not_le_of_gt hxy) (hj ▸ (redPos_le_iff d j x).2 h))
      have hjv : j.val = (gap d x).val+1 := by
        change (gap d x).val < j.val at hgj
        by_contra hn
        let k : Fin 6 := ⟨(gap d x).val+1,by omega⟩
        have hkj : k < j := (show (gap d x).val+1 < j.val by omega)
        have hk := (redPos_strict d) hkj
        rw [hj] at hk
        change (redPos d k).val < y.val at hk
        have hle : redPos d k ≤ x := (show (redPos d k).val ≤ x.val by omega)
        have hkg := (redPos_le_iff d k x).mp hle
        change (gap d x).val+1 ≤ (gap d x).val at hkg
        omega
      rw [nextRed, if_neg blue, ← hj, gap_redPos]
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add_one_of_lt' (by omega : (gap d x).val+1 < 6)]
      exact hjv
  · have heq : x.val+1 = 2*(n+3) := by have := x.isLt; omega
    rw [heq,Nat.mod_self] at hv
    have hy0 : y = 0 := Fin.ext hv
    have hlast : gap d x = (5 : Fin 6) := by
      have hx : redPos d 5 ≤ x := (show (redPos d 5).val ≤ x.val by have := (redPos d 5).isLt; omega)
      have hh := (redPos_le_iff d 5 x).mp hx
      apply Fin.ext
      change 5 ≤ (gap d x).val at hh
      change (gap d x).val = 5
      omega
    rw [hy0,hlast,← redPos_zero d,nextRed_redPos]
    decide

theorem nextRed_face_step (d : PositionedPairing n) (x : Dart n) :
    nextRed d (face d x) = nextRed d x ∨ nextRed d (face d x) = reducedFace d (nextRed d x) := by
  by_cases hx : x ∈ d.val.blue
  · left
    rw [face_blue _ hx,nextRed_clockwise,nextRed,if_pos hx]
  · obtain ⟨i,rfl⟩ := (redPos_range d x).2 hx
    right
    rw [face_at_red,nextRed_clockwise,gap_redPos,nextRed_redPos]
    rfl

private theorem red_target_self (d : PositionedPairing n) {x : Dart n} (hx : x ∉ d.val.blue) :
    redPos d (nextRed d x) = x := by
  obtain ⟨i,rfl⟩ := (redPos_range d x).2 hx
  rw [nextRed_redPos]

/-- The erased blue run connects each dart to the red dart representing it. -/
theorem face_to_red (d : PositionedPairing n) (x : Dart n) :
    (face d).SameCycle x (redPos d (nextRed d x)) := by
  by_cases hx : x ∈ d.val.blue
  · let y := clockwise n x
    have hs : (face d).SameCycle x y := by
      rw [show y = face d x from (face_blue d hx).symm]
      exact SameCycle.rfl.apply_right
    have he : nextRed d y = nextRed d x := by
      rw [show nextRed d y = _ from nextRed_clockwise d x]
      simp [nextRed,hx]
    rw [← he]
    by_cases hy : y ∈ d.val.blue
    · have hv : x.val < y.val := by
        have h := clockwise_val x
        change y.val = _ at h
        by_cases hlt : x.val+1 < 2*(n+3)
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have heq : x.val+1 = 2*(n+3) := by have := x.isLt; omega
          rw [heq,Nat.mod_self] at h
          have e : y = 0 := Fin.ext h
          exact False.elim (d.rootRed ((congrArg (fun z => z ∈ d.val.blue) e).mp hy))
      exact hs.trans (face_to_red d y)
    · rw [red_target_self d hy]; exact hs
  · rw [red_target_self d hx]
termination_by 2*(n+3) - x.val
decreasing_by have := y.isLt; omega

theorem expand_red_cycle (d : PositionedPairing n) (i j : Fin 6)
    (h : (reducedFace d).SameCycle i j) : (face d).SameCycle (redPos d i) (redPos d j) := by
  have hs (k : Fin 6) : (face d).SameCycle (redPos d k) (redPos d (reducedFace d k)) := by
    have hp := face_to_red d (face d (redPos d k))
    rw [face_at_red,nextRed_clockwise,gap_redPos] at hp
    have h1 : (face d).SameCycle (redPos d k) (face d (redPos d k)) := SameCycle.rfl.apply_right
    rw [face_at_red] at h1
    exact h1.trans hp
  obtain ⟨t,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction t with
  | zero => simpa using (SameCycle.refl (face d) (redPos d i))
  | succ t ih => rw [pow_succ',mul_apply]; exact ih.trans (hs _)

theorem project_face_cycle (d : PositionedPairing n) (x y : Dart n) :
    (face d).SameCycle x y ↔ (reducedFace d).SameCycle (nextRed d x) (nextRed d y) := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction t with
    | zero => simpa using (SameCycle.refl (reducedFace d) (nextRed d x))
    | succ t ih =>
      rw [pow_succ',mul_apply]
      rcases nextRed_face_step d ((face d^t) x) with h | h
      · rw [h]; exact ih
      · rw [h]; exact ih.apply_right
  · intro h
    exact (face_to_red d x).trans ((expand_red_cycle d _ _ h).trans (face_to_red d y).symm)

section OrbitMinima
variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

noncomputable def minima (a : Perm X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∀ k : ℕ, x ≤ (a^k) x

private noncomputable def least (a : Perm X) (x : X) : X := by
  classical
  exact (Finset.univ.filter (a.SameCycle x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.rfl⟩⟩

private theorem belongs (a : Perm X) (x : X) : a.SameCycle x (least a x) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem lower (a : Perm X) {x y : X} (h : a.SameCycle x y) : least a x ≤ y := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

private theorem same_least {a : Perm X} {x y : X} (h : a.SameCycle x y) :
    least a x = least a y := le_antisymm
  (lower a (h.trans (belongs a _))) (lower a (h.symm.trans (belongs a _)))

private theorem mem_minima (a : Perm X) (x : X) : x ∈ minima a ↔ least a x = x := by
  classical
  simp only [minima,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (belongs a x).exists_nat_pow_eq
    exact le_antisymm (lower a SameCycle.rfl) (hk ▸ h k)
  · intro h k
    calc
      x = least a x := h.symm
      _ ≤ (a^k) x := lower a (show a.SameCycle x ((a^k) x) from ⟨(k:ℤ),by simp⟩)

/-- A surjective map of finite dart sets which reflects and preserves orbit
equivalence induces a bijection of their cycle minima. -/
theorem cycle_count_projection (a : Perm X) (b : Perm Y) (π : X → Y) (s : Y → X)
    (section_eq : ∀ i, π (s i) = i)
    (orbits : ∀ x y, a.SameCycle x y ↔ b.SameCycle (π x) (π y)) :
    (minima a).card = (minima b).card := by
  classical
  apply Finset.card_bij' (fun x _ => least b (π x)) (fun y _ => least a (s y))
  · intro x _; exact (mem_minima _ _).2 (same_least (belongs b _).symm)
  · intro y _; exact (mem_minima _ _).2 (same_least (belongs a _).symm)
  · intro x hx
    apply (same_least (y := x) ?_).trans ((mem_minima _ _).1 hx)
    apply (orbits _ _).2
    rw [section_eq]
    exact (belongs b _).symm
  · intro y hy
    apply (same_least (y := y) ?_).trans ((mem_minima _ _).1 hy)
    have h := (orbits _ _).1 (belongs a (s y)).symm
    rwa [section_eq] at h

end OrbitMinima

/-- Deleting all blue positions preserves the face count for every positioned
pairing, before any genus, tree, or nonseparability constraint is imposed. -/
theorem face_card_project (d : PositionedPairing n) :
    cycles (d.val.decode.rotation * d.val.partner) = (minima (reducedFace d)).card :=
  cycle_count_projection (face d) (reducedFace d) (nextRed d) (redPos d)
    (nextRed_redPos d) (project_face_cycle d)

/-- The projected red pairing of an original valid diagram has two faces. -/
theorem red_face_count (d : RedDiagrams n) : (minima (reducedFace d.positioned)).card = 2 :=
  (face_card_project d.positioned).symm.trans d.property.1.2.2.2.1

#print axioms face_card_project
#print axioms red_face_count
end A006415.ChordProof
