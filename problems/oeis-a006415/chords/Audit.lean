import MapCount
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! An exact closed-cut test for the vertex-splitting condition of MapData.Valid. -/
namespace A006415.Audit
open Equiv

variable {α : Type*}
def Closed (p : Perm α) (S : α → Prop) : Prop := ∀ z, S (p z) ↔ S z

theorem perm_closed [Finite α] (p : Perm α) (S : α → Prop)
    (h : ∀ z, S z → S (p z)) : Closed p S := by
  have hpow (i : ℕ) (w : α) : S w → S ((p^i) w) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (h _).comp ih
  intro z
  obtain ⟨i, hi⟩ := (Perm.SameCycle.rfl (f:=p) (x:=z)).apply_left.exists_nat_pow_eq
  exact ⟨fun hs => hi ▸ hpow i (p z) hs, h z⟩

theorem not_connected_iff {n : ℕ} (r a : Perm (Dart n)) :
    ¬ connected r a Finset.univ ↔
      ∃ S : Dart n → Prop, (∃ x, S x) ∧ (∃ y, ¬S y) ∧ Closed r S ∧ Closed a S := by
  classical
  constructor
  · intro hn
    unfold connected at hn
    push Not at hn
    obtain ⟨x,y,hn⟩ := hn
    let S : Dart n → Prop := fun z => Relation.ReflTransGen
      (fun u v => r u = v ∨ (u ∈ (Finset.univ : Finset (Dart n)) ∧ a u = v)) x z
    exact ⟨S, ⟨x,.refl⟩, ⟨y,hn⟩, perm_closed r S (fun _ h => h.tail (.inl rfl)),
      perm_closed a S (fun z h => h.tail (.inr ⟨Finset.mem_univ z,rfl⟩))⟩
  · rintro ⟨S,⟨x,hx⟩,⟨y,hy⟩,hr,ha⟩ hall
    apply hy
    clear hy
    have path := hall x y
    induction path with
    | refl => exact hx
    | tail _ step ih =>
      rcases step with eq | ⟨_,eq⟩
      · exact eq ▸ (hr _).2 ih
      · exact eq ▸ (ha _).2 ih

/-- A set whose membership changes at precisely one entrance and one exit.
For a one-cycle permutation this is an ordinary proper nonempty cyclic interval. -/
def Arc (c : Perm α) (S : α → Prop) : Prop :=
  ∃ u v, ¬ S u ∧ S v ∧ S (c u) ∧ ¬ S (c v) ∧
    ∀ z, z ≠ u → z ≠ v → (S (c z) ↔ S z)

theorem sameCycle_of_arc [Finite α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬ S u) (hv : S v) (hru : S (r u))
    (hrest : ∀ z, z ≠ u → z ≠ v → (S (r z) ↔ S z)) : r.SameCycle u v := by
  classical
  by_contra hcycle
  let T := fun z => S z ∧ r.SameCycle u z
  have hclosed : Closed r T := perm_closed r T (by
    rintro z ⟨hs,hz⟩
    have hzu : z ≠ u := by rintro rfl; exact hu hs
    have hzv : z ≠ v := by rintro rfl; exact hcycle hz
    exact ⟨(hrest z hzu hzv).2 hs, hz.apply_right⟩)
  exact hu ((hclosed u).1 ⟨hru, Perm.SameCycle.rfl.apply_right⟩).1

theorem closed_swap_of_arc [DecidableEq α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬ S u) (hv : S v) (hru : S (r u)) (hrv : ¬ S (r v))
    (hrest : ∀ z, z ≠ u → z ≠ v → (S (r z) ↔ S z)) :
    Closed (r * swap u v) S := by
  intro z
  rw [Perm.mul_apply]
  by_cases hzu : z = u
  · subst z; simp [hu,hrv]
  by_cases hzv : z = v
  · subst z; simp [hv,hru]
  simpa [swap_apply_of_ne_of_ne hzu hzv] using hrest z hzu hzv

def SplitSafe {n : ℕ} (r a : Perm (Dart n)) : Prop :=
  ∀ x y, x ≠ y → (∃ j : ℕ, (r ^ j) x = y) → connected (r * swap x y) a Finset.univ

private theorem arc_from_swap [DecidableEq α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬S u) (hv : S v) (h : Closed (r * swap u v) S) : Arc r S := by
  refine ⟨u,v,hu,hv,?_,?_,?_⟩
  · simpa using (h v).2 hv
  · simpa using fun hn => hu ((h u).1 hn)
  · intro z hzu hzv
    simpa [Perm.mul_apply,swap_apply_of_ne_of_ne hzu hzv] using h z

theorem splitSafe_iff_no_arc {n : ℕ} (r a : Perm (Dart n))
    (hconnected : connected r a Finset.univ) :
    SplitSafe r a ↔ ¬ ∃ S : Dart n → Prop, Closed a S ∧ Arc r S := by
  classical
  constructor
  · rintro hs ⟨S,ha,u,v,hu,hv,hru,hrv,hrest⟩
    have huv : u ≠ v := by rintro rfl; exact hu hv
    have hcyc := sameCycle_of_arc r S u v hu hv hru hrest
    have hfail := (not_connected_iff (r * swap u v) a).2
      ⟨S,⟨v,hv⟩,⟨u,hu⟩,closed_swap_of_arc r S u v hu hv hru hrv hrest,ha⟩
    exact hfail (hs u v huv hcyc.exists_nat_pow_eq)
  · intro hno x y _ _
    by_contra hfail
    obtain ⟨S,hp,hn,hr,ha⟩ := (not_connected_iff (r * swap x y) a).1 hfail
    have hdiff : ¬(S x ↔ S y) := by
      intro heq
      apply (not_connected_iff r a).2 ⟨S,hp,hn,?_,ha⟩ hconnected
      intro z
      by_cases hzx : z=x
      · subst z; simpa using (hr y).trans heq.symm
      by_cases hzy : z=y
      · subst z; simpa using (hr x).trans heq
      simpa [Perm.mul_apply,swap_apply_of_ne_of_ne hzx hzy] using hr z
    apply hno
    by_cases hx : S x
    · have hy : ¬S y := fun h => hdiff (iff_of_true hx h)
      rw [swap_comm x y] at hr
      exact ⟨S,ha,arc_from_swap r S y x hy hx hr⟩
    · have hy : S y := by by_contra h; exact hdiff (iff_of_false hx h)
      exact ⟨S,ha,arc_from_swap r S x y hx hy hr⟩

theorem arc_flip {r b : Perm α} {S : α → Prop} (bi : ∀ z, b (b z) = z)
    (bs : Closed b S) (h : Arc r S) : Arc (r * b) S := by
  obtain ⟨u,v,hu,hv,hru,hrv,hrest⟩ := h
  refine ⟨b u,b v,fun h => hu ((bs u).1 h),(bs v).2 hv,?_,?_,?_⟩
  · simpa [Perm.mul_apply,bi] using hru
  · simpa [Perm.mul_apply,bi] using hrv
  · intro z hzu hzv
    have bu : b z ≠ u := by intro hh; exact hzu (by simpa [bi] using congrArg b hh)
    have bv : b z ≠ v := by intro hh; exact hzv (by simpa [bi] using congrArg b hh)
    exact (hrest (b z) bu bv).trans (bs z)

/-- Splitting the labelled map disconnects it exactly when its tree contour
carries a partner-closed set with a single entrance and exit. -/
theorem contour_cut_iff {n : ℕ} (r a b : Perm (Dart n))
    (hc : connected r a Finset.univ)
    (bi : ∀ z, b (b z) = z) (color : ∀ z, b z = z ∨ b z = a z) :
    SplitSafe r a ↔ ¬ ∃ S : Dart n → Prop, Closed a S ∧ Arc (r * b) S := by
  rw [splitSafe_iff_no_arc r a hc]
  have bins (S : Dart n → Prop) (ha : Closed a S) : Closed b S := by
    intro z; rcases color z with h | h
    · simp [h]
    · simpa [h] using ha z
  have cancel : (r * b) * b = r := by ext z; simp [Perm.mul_apply,bi]
  constructor
  · rintro h ⟨S,ha,hs⟩
    exact h ⟨S,ha,cancel ▸ arc_flip bi (bins S ha) hs⟩
  · rintro h ⟨S,ha,hs⟩
    exact h ⟨S,ha,arc_flip bi (bins S ha) hs⟩

def partialPartner {n : ℕ} (a : Perm (Dart n)) (t : Finset (Dart n))
    (invol : a * a = 1) (pair : ∀ z, z ∈ t ↔ a z ∈ t) : Perm (Dart n) :=
  Function.Involutive.toPerm (fun z => if z ∈ t then a z else z) (by
    intro z
    have ha : a (a z) = z := congrArg (fun (p : Perm (Dart n)) => p z) invol
    by_cases hz : z ∈ t
    · simp [hz,(pair z).1 hz,ha]
    · simp [hz])

theorem valid_no_closed_contour_arc {n : ℕ} (d : MapData n) (valid : d.Valid) :
    ∃ b : Perm (Dart n),
      (∀ z, b z = if z ∈ d.tree then d.partner z else z) ∧
      ¬ ∃ S : Dart n → Prop, Closed d.partner S ∧ Arc (d.rotation * b) S := by
  obtain ⟨hai, _, _, _, hconn, hsplit, hpair, _, _⟩ := valid
  let b := partialPartner d.partner d.tree hai hpair
  have hb (z : Dart n) : b z = if z ∈ d.tree then d.partner z else z := rfl
  have bi (z : Dart n) : b (b z) = z := by
    have ha : d.partner (d.partner z) = z :=
      congrArg (fun (p : Perm (Dart n)) => p z) hai
    by_cases hz : z ∈ d.tree
    · simp [hb,hz,(hpair z).1 hz,ha]
    · simp [hb,hz]
  have color (z : Dart n) : b z = z ∨ b z = d.partner z := by
    by_cases hz : z ∈ d.tree <;> simp [hb,hz]
  exact ⟨b,hb,(contour_cut_iff _ _ _ hconn bi color).1 hsplit⟩

#print axioms contour_cut_iff
#print axioms valid_no_closed_contour_arc
end A006415.Audit
