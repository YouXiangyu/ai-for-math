import Intervals
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace A006415.Audit
open Equiv
variable {n : ℕ}

noncomputable section
open Classical in
def vertices (r : Perm (Dart n)) : Finset (Dart n) :=
  Finset.univ.filter fun x => ∀ j : ℕ, x ≤ (r ^ j) x

def orbit (r : Perm (Dart n)) (x : Dart n) : Finset (Dart n) := by
  classical exact Finset.univ.filter (r.SameCycle x)

private theorem orbit_mem (r : Perm (Dart n)) (x y : Dart n) :
    y ∈ orbit r x ↔ r.SameCycle x y := by classical simp [orbit]

private theorem orbit_eq (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    orbit r x = orbit r y := by
  ext z
  simp only [orbit_mem]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

def represent (r : Perm (Dart n)) (x : Dart n) : (vertices r : Finset (Dart n)) := by
  classical
  have ne : (orbit r x).Nonempty := ⟨x,(orbit_mem r x x).2 .rfl⟩
  let m := (orbit r x).min' ne
  have hm : r.SameCycle x m := (orbit_mem r x m).1 (Finset.min'_mem _ _)
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro j
  exact Finset.min'_le _ _ ((orbit_mem r x _).2 (hm.pow_right (n:=j)))

private theorem represent_same (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    represent r x = represent r y := by
  apply Subtype.ext
  have aux (s t : Finset (Dart n)) (eq : s=t) (hs : s.Nonempty) (ht : t.Nonempty) :
      s.min' hs = t.min' ht := by subst t; rfl
  exact aux _ _ (orbit_eq r h) ⟨x,(orbit_mem r _ _).2 .rfl⟩
    ⟨y,(orbit_mem r _ _).2 .rfl⟩

private theorem represent_surjective (r : Perm (Dart n)) :
    Function.Surjective (represent r) := by
  classical
  intro x
  refine ⟨x.val,Subtype.ext ?_⟩
  have minimal := (Finset.mem_filter.mp x.property).2
  have ne : (orbit r x.val).Nonempty := ⟨x.val,(orbit_mem r _ _).2 .rfl⟩
  change (orbit r x.val).min' ne = x.val
  apply le_antisymm (Finset.min'_le _ _ ((orbit_mem r _ _).2 .rfl))
  obtain ⟨j,eq⟩ := ((orbit_mem r _ _).1 (Finset.min'_mem _ ne)).exists_nat_pow_eq
  exact eq ▸ minimal j

def smallEnds (a : Perm (Dart n)) (T : Finset (Dart n)) :=
  T.filter fun z => z < a z

theorem twice_smallEnds (a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) : 2 * (smallEnds a T).card = T.card := by
  classical
  let P := smallEnds a T
  let Q := T.filter fun z => ¬ z < a z
  have eq : P.image a = Q := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨xt,xlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(pair x).1 xt,by simpa [inv] using not_lt_of_ge xlt.le⟩
    · intro hz
      obtain ⟨zt,zle⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨a z,Finset.mem_filter.mpr ⟨(pair z).1 zt,?_⟩,inv z⟩
      rw [inv]
      exact lt_of_le_of_ne (le_of_not_gt zle) (free z)
  have card : P.card = Q.card := by
    rw [← eq,Finset.card_image_of_injective _ a.injective]
  have total : P.card + Q.card = T.card := Finset.card_filter_add_card_filter_not _
  change 2 * P.card = _
  omega

/-- Even with loops and parallel edges in the dart description, a connected
set of matched edges must have at least one fewer edge than rotation cycles. -/
theorem edge_lower_bound (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (conn : connected r a T) :
    cycles r ≤ (smallEnds a T).card+1 := by
  classical
  let V := ↥(vertices r)
  let p : Dart n → V := represent r
  let E := (smallEnds a T).image fun z => s(p z,p (a z))
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have reachA (z : Dart n) (hz : z ∈ T) : G.Reachable (p z) (p (a z)) := by
    by_cases he : p z = p (a z)
    · rw [he]
    apply SimpleGraph.Adj.reachable
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    refine ⟨?_,he⟩
    by_cases zlt : z < a z
    · exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,zlt⟩,rfl⟩
    · have azlt := lt_of_le_of_ne (le_of_not_gt zlt) (free z)
      exact Finset.mem_image.mpr ⟨a z,Finset.mem_filter.mpr
        ⟨(pair z).1 hz,by simpa [inv] using azlt⟩,by simp [inv,Sym2.eq_swap]⟩
  have pre : G.Preconnected := by
    intro u v
    obtain ⟨x,rfl⟩ := represent_surjective r u
    obtain ⟨y,rfl⟩ := represent_surjective r v
    have path := conn x y
    change G.Reachable (p x) (p y)
    induction path with
    | refl => rfl
    | tail _ h ih =>
      rcases h with e | ⟨hz,e⟩
      · subst_vars
        have rep (z : Dart n) : p (r z) = p z := represent_same r Perm.SameCycle.rfl.apply_left
        simpa only [rep] using ih
      · subst_vars; exact ih.trans (reachA _ hz)
  have non : Nonempty V := ⟨p 0⟩
  have gv : G.Connected := ⟨pre⟩
  have bound := gv.card_vert_le_card_edgeSet_add_one
  have vc : Nat.card V = cycles r := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rfl
  have ec : Nat.card G.edgeSet ≤ E.card := by
    have sub : G.edgeSet ⊆ (E : Set (Sym2 V)) := by
      change (SimpleGraph.fromEdgeSet _).edgeSet ⊆ _
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have inj := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
    simpa [Nat.card_eq_fintype_card] using inj
  have eb : E.card ≤ (smallEnds a T).card := Finset.card_image_le
  omega

#print axioms edge_lower_bound
end
end A006415.Audit
