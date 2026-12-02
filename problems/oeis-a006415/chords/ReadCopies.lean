import BlueSupport
import WeightedExt

namespace A006415.ChordProof
open SixSlots

private def additional {k : ℕ} (count : Fin k → ℕ) : Multiset (Fin k) :=
  ∑ i : Fin k, Multiset.replicate (count i-1) i

private theorem additional_card {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i)
    (hs : ∑ i, count i = n) : (additional count).card + k = n := by
  rw [additional, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  have h : ∑ i : Fin k, ((count i-1)+1) = ∑ i, count i :=
    Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hp i))
  simpa [Finset.sum_add_distrib,hs] using h

private theorem additional_count {k : ℕ} (count : Fin k → ℕ) (i : Fin k) :
    (additional count).count i = count i-1 := by
  simp [additional,Multiset.count_sum',Multiset.count_replicate]

def copiesFrom {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i) (hs : ∑ i, count i = n) :
    Copies n k := by
  have hcard := additional_card count hp hs
  have hk : k ≤ n := by omega
  unfold Copies
  rw [if_pos hk]
  exact ⟨additional count,by omega⟩

theorem copiesFrom_read {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i)
    (hs : ∑ i, count i = n) (i : Fin k) :
    multiplicity (copiesFrom count hp hs) i = count i := by
  have hcard := additional_card count hp hs
  have hk : k ≤ n := by omega
  have h : (extras (copiesFrom count hp hs)).toMultiset = additional count := by
    simp [extras,copiesFrom,hk]
    let z : Sym (Fin k) (n-k) := ⟨additional count,by omega⟩
    refine congrArg (fun t : Sym (Fin k) (n-k) => t.toMultiset) (a₂ := z) ?_
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  rw [SixSlots.multiplicity,h,additional_count]
  have := hp i
  omega

variable {n : ℕ} {k : Fin 10}
private def countAt (p : PositionedPairing n) (s : Shape k) (i : Fin k) : ℕ :=
  blueMultiplicity p ((indexOccupied s) i).val

private theorem countAt_pos (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p)
    (i : Fin k) : 0 < countAt p s i := by
  apply (mem_blueSupport _ _).1
  rw [← ho]
  exact ((indexOccupied s) i).property

private theorem countAt_sum (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    ∑ i, countAt p s i = n := by
  unfold countAt
  rw [(indexOccupied s).sum_comp (fun e => blueMultiplicity p e.val), Finset.sum_coe_sort]
  rw [ho,blueMultiplicity_sum]

def weightFromShape (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    WeightedSupport n :=
  ⟨k,s,copiesFrom (countAt p s) (countAt_pos p s ho) (countAt_sum p s ho)⟩

theorem weightFromShape_red (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    redPattern (weightFromShape p s ho) = s.2.1.val.1 := rfl

theorem weightFromShape_counts (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    weightAt (weightFromShape p s ho) = blueMultiplicity p := by
  funext e
  by_cases he : e ∈ occupied s
  · change (if h : e ∈ occupied s then _ else 0) = _
    rw [dif_pos he]
    change SixSlots.multiplicity (copiesFrom (countAt p s) (countAt_pos p s ho) (countAt_sum p s ho)) ((indexOccupied s).symm ⟨e,he⟩) = _
    rw [copiesFrom_read]
    simp [countAt]
  · change (if h : e ∈ occupied s then _ else 0) = _
    rw [dif_neg he]
    have hz : ¬0 < blueMultiplicity p e := fun h => he (ho ▸ (mem_blueSupport p e).2 h)
    omega

end A006415.ChordProof
