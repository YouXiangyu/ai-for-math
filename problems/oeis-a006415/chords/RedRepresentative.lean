import Enumerators

namespace A006415.SixSlots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem representative_of_perm : ∀ p : Equiv.Perm Slot,
    (∀ i, p (p i) = i ∧ p i ≠ i) →
    ∃! r : reds.toFinset, ∀ i, pairMate r.val i = p i := by
  unfold ExistsUnique
  decide

theorem representative_of_mate (f : Slot → Slot) (inv : Function.Involutive f)
    (fixedFree : ∀ i, f i ≠ i) : ∃! r : reds.toFinset, ∀ i, pairMate r.val i = f i := by
  let p : Equiv.Perm Slot := ⟨f,f,inv,inv⟩
  exact representative_of_perm p (fun i => ⟨inv i, fixedFree i⟩)

end A006415.SixSlots
