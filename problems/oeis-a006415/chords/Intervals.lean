import Chords

namespace A006415.Audit
open Equiv
variable {N : ℕ}

private theorem rot_constant {P : Point N → Prop} (h : Closed (finRotate (N+1)) P) :
    ∀ z : Point N, P z ↔ P 0 := by
  have walk (j : ℕ) : ∀ hj : j ≤ N, P ⟨j,by omega⟩ ↔ P 0 := by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      let z : Point N := ⟨j,by omega⟩
      have ne : z ≠ Fin.last N := by
        intro e
        have he := congrArg Fin.val e
        simp [z] at he
        omega
      have next : finRotate (N+1) z = ⟨j+1,by omega⟩ := Fin.ext (coe_finRotate_of_ne_last ne)
      rw [← next]
      exact (h z).trans (ih (by omega))
  exact fun z => walk z.val (by omega)

private def Segment (u v z : Point N) : Prop := u.val < z.val ∧ z.val ≤ v.val

private theorem segment_cut (u v : Point N) (huv : u < v) :
    ¬ Segment u v u ∧ Segment u v v ∧ Segment u v (finRotate _ u) ∧
    ¬ Segment u v (finRotate _ v) ∧
    ∀ z, z ≠ u → z ≠ v → (Segment u v (finRotate _ z) ↔ Segment u v z) := by
  have huv' : u.val < v.val := huv
  have une : u ≠ Fin.last N := by
    intro e; have he := congrArg Fin.val e; simp at he; omega
  unfold Segment
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [coe_finRotate_of_ne_last une]; omega
  · rw [coe_finRotate]; split <;> omega
  · intro z hzu hzv
    have nzu : z.val ≠ u.val := fun e => hzu (Fin.ext e)
    have nzv : z.val ≠ v.val := fun e => hzv (Fin.ext e)
    rw [coe_finRotate]
    split
    · rename_i e; have he := congrArg Fin.val e; simp at he; omega
    · omega

private theorem arc_is_segment (S : Point N → Prop) (u v : Point N) (huv : u < v)
    (hu : ¬S u) (hv : S v) (hru : S (finRotate _ u)) (hrv : ¬S (finRotate _ v))
    (hs : ∀ z, z ≠ u → z ≠ v → (S (finRotate _ z) ↔ S z)) :
    ∀ z, S z ↔ Segment u v z := by
  obtain ⟨ju,jv,jru,jrv,hj⟩ := segment_cut u v huv
  let P := fun z => (S z ↔ Segment u v z)
  have stable : Closed (finRotate _) P := by
    intro z
    by_cases zu : z=u
    · subst z; exact iff_of_true (iff_of_true hru jru) (iff_of_false hu ju)
    by_cases zv : z=v
    · subst z; exact iff_of_true (iff_of_false hrv jrv) (iff_of_true hv jv)
    exact iff_congr (hs z zu zv) (hj z zu zv)
  have init : P u := iff_of_false hu ju
  exact fun z => (rot_constant stable z).2 ((rot_constant stable u).1 init)

private theorem segment_convex (u v : Point N) : OrderConvex (Segment u v) := by
  rintro x y z ⟨hx,_⟩ ⟨_,hz⟩ xy yz
  exact ⟨lt_of_lt_of_le hx (show x.val ≤ y.val from xy),
      le_trans (show y.val ≤ z.val from yz) hz⟩

private theorem interval_to_arc (S : Point N → Prop)
    (nonempty : ∃ z, S z) (h0 : ¬ S 0) (hc : OrderConvex S) : Arc (finRotate _) S := by
  classical
  let F := Finset.univ.filter S
  have mem (z : Point N) : z ∈ F ↔ S z := by simp [F]
  obtain ⟨z,hz⟩ := nonempty
  have hne : F.Nonempty := ⟨z,(mem z).2 hz⟩
  let lo := F.min' hne
  let hi := F.max' hne
  have hLo : S lo := (mem _).1 (F.min'_mem _)
  have hHi : S hi := (mem _).1 (F.max'_mem _)
  have hlo : 0 < lo.val := by
    by_contra! neg
    have ez : lo = 0 := Fin.ext (show lo.val = 0 by omega)
    exact h0 (ez ▸ hLo)
  let u : Point N := ⟨lo.val - 1,by have := lo.isLt; omega⟩
  have up : u.val + 1 = lo.val := by dsimp [u]; omega
  have lh : lo ≤ hi := F.min'_le_max' hne
  have uh : u < hi := by change u.val < hi.val; have ll : lo.val ≤ hi.val := lh; omega
  have equals (k : Point N) : S k ↔ Segment u hi k := by
    constructor
    · intro hk
      have x : lo.val ≤ k.val := F.min'_le _ ((mem _).2 hk)
      have y : k.val ≤ hi.val := F.le_max' _ ((mem _).2 hk)
      exact ⟨by omega,y⟩
    · rintro ⟨q,e⟩
      exact hc lo k hi hLo hHi (show lo.val ≤ k.val by omega) e
  obtain ⟨ju,jv,jru,jrv,jrest⟩ := segment_cut u hi uh
  exact ⟨u,hi,fun h => ju ((equals _).1 h),(equals _).2 jv,(equals _).2 jru,
    fun h => jrv ((equals _).1 h),fun k ku kv =>
    ((equals _).trans (jrest _ ku kv)).trans (equals _).symm⟩

private theorem ordered_obstruction (a : Perm (Point N)) (S : Point N → Prop)
    (ha : Closed a S) (u v : Point N) (huv : u < v)
    (hu : ¬S u) (hv : S v) (hru : S (finRotate _ u)) (hrv : ¬S (finRotate _ v))
    (hs : ∀ z, z ≠ u → z ≠ v → (S (finRotate _ z) ↔ S z)) :
    ∃ T : Point N → Prop, (∃ w, T w) ∧ ¬ T 0 ∧ Closed a T ∧ OrderConvex T := by
  have e := arc_is_segment S u v huv hu hv hru hrv hs
  refine ⟨Segment u v,⟨v,(e v).1 hv⟩,?_,?_,segment_convex u v⟩
  · simp [Segment]
  · intro z; exact ((e _).symm.trans (ha z)).trans (e _)

/-- A dart-matching intersection graph is connected precisely when its oriented
circle has no matching-invariant proper interval. -/
theorem chordConnected_iff_no_arc (a : Perm (Point N)) :
    ChordConnected a ↔ ¬ ∃ S : Point N → Prop, Closed a S ∧ Arc (finRotate _) S := by
  classical
  rw [chordConnected_iff]
  constructor
  · rintro h ⟨S,ha,u,v,hu,hv,hru,hrv,hrest⟩
    apply h
    rcases lt_trichotomy u v with lt | eq | gt
    · exact ordered_obstruction a S ha u v lt hu hv hru hrv hrest
    · exact (hu (eq ▸ hv)).elim
    · apply ordered_obstruction a (fun t => ¬ S t) (fun z => not_congr (ha z)) v u gt
      · exact fun hn => hn hv
      · exact hu
      · exact hrv
      · exact fun hn => hn hru
      · exact fun z zv zu => not_congr (hrest z zu zv)
  · rintro h ⟨S,nonempty,hz,ha,hconv⟩
    exact h ⟨S,ha,interval_to_arc S nonempty hz hconv⟩

private theorem transport_obstruction {α β : Type*} (e : α ≃ β)
    {a c : Perm α} {a' c' : Perm β} (ha : ∀ z, e (a z) = a' (e z))
    (hc : ∀ z, e (c z) = c' (e z))
    (h : ∃ S : α → Prop, Closed a S ∧ Arc c S) :
    ∃ T : β → Prop, Closed a' T ∧ Arc c' T := by
  obtain ⟨S,hsa,u,v,hu,hv,hcu,hcv,hrest⟩ := h
  let T := fun x => S (e.symm x)
  have t (x : α) : T (e x) ↔ S x := by simp [T]
  refine ⟨T,?_,e u,e v,fun h => hu ((t u).1 h),(t v).2 hv,?_,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← ha z]
    exact ((t _).trans (hsa z)).trans (t z).symm
  · rw [← hc u]; exact (t _).2 hcu
  · rw [← hc v]; exact fun h => hcv ((t _).1 h)
  · intro y yu yv
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← hc z]
    exact ((t _).trans (hrest _ (fun h => yu (congrArg e h))
      (fun h => yv (congrArg e h)))).trans (t _).symm

/-- Under any indexing that reads the tree contour in cyclic order, the
original MapData vertex-split predicate is exactly chord-intersection
connectivity. No degree restriction or free-action hypothesis is needed. -/
theorem splitSafe_iff_chordConnected {n N : ℕ} (r a b : Perm (Dart n))
    (e : Dart n ≃ Point N) (a' : Perm (Point N))
    (ha : ∀ z, e (a z) = a' (e z)) (hc : ∀ z, e ((r * b) z) = finRotate _ (e z))
    (conn : connected r a Finset.univ) (bi : ∀ z, b (b z) = z)
    (color : ∀ z, b z = z ∨ b z = a z) : SplitSafe r a ↔ ChordConnected a' := by
  rw [contour_cut_iff r a b conn bi color,chordConnected_iff_no_arc]
  have rev {p : Perm (Dart n)} {q : Perm (Point N)} (h : ∀ z, e (p z) = q (e z))
      (y : Point N) : e.symm (q y) = p (e.symm y) := by
    apply e.injective
    simpa using (h (e.symm y)).symm
  exact not_congr ⟨transport_obstruction e ha hc,
    transport_obstruction e.symm (rev ha) (rev hc)⟩

#print axioms splitSafe_iff_chordConnected
#print axioms chordConnected_iff_no_arc
end A006415.Audit
