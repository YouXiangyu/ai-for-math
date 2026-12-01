import OMAReductions.R_mo_94765_R1

/-! An equal-length family with an exact first separating multiplier. -/
namespace DigitSumFirst
open OMA.S_mo_94765
open OMA.R_mo_94765_R1

/-- Subtracting from the last decimal digit without borrowing. -/
private lemma no_borrow {x u : ℕ} (h : u ≤ x % 10) :
    digitSum (x-u) + u = digitSum x := by
  have hu := Nat.mod_lt x (by decide : 0 < 10)
  rw [ds_split (x-u), ds_split x]
  have hq : (x-u)/10 = x/10 := by omega
  have hr : (x-u)%10 + u = x%10 := by omega
  rw [hq]
  omega

/-- Multiplication by 2 or 5 preserves the digit-sum plateau of a block of nines
for every factor between 1 and Q inclusive. -/
theorem plateau (k c n : ℕ) (hk : 0 < k) (hc : c=2 ∨ c=5)
    (hn : 0 < n) (hnQ : n ≤ 10^k) :
    digitSum (n * (c * (10^k-1))) = 9*k := by
  let Q := 10^k
  have hQ : 10 ≤ Q := by
    dsimp [Q]
    simpa using (Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) hk)
  have hc0 : 0 < c := by rcases hc with rfl|rfl <;> decide
  have hc10 : c < 10 := by rcases hc with rfl|rfl <;> decide
  have hcn : 0 < c*n := Nat.mul_pos hc0 hn
  let u := (c*n-1)/Q
  let x := (c*n-1)%Q
  have hx : x < Q := Nat.mod_lt _ (by omega)
  have hdec : u*Q + x = c*n-1 := by simpa [u,x,Nat.mul_comm] using Nat.div_add_mod (c*n-1) Q
  have hu : u < c := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<Q)).2
    have := Nat.mul_le_mul_left c hnQ
    change c*n ≤ c*Q at this
    omega
  have hQdvd : 10 ∣ Q := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    exact ⟨10^t,by simp [Q,pow_succ,Nat.mul_comm]⟩
  have hxu : u ≤ x%10 := by
    have hh : x%10 = (c*n-1)%10 := Nat.mod_mod_of_dvd _ hQdvd
    rw [hh]
    rcases hc with rfl|rfl <;> omega
  have hux : u ≤ x := hxu.trans (Nat.mod_le _ _)
  have hxr : x-u < Q := (Nat.sub_le x u).trans_lt hx
  have hlow : Q-1-x < Q := by omega
  have hsmall := ds_small u (by omega)
  have hcomp := ds_complement k x hx
  have hcut : n*(c*(Q-1)) = Q*(Q*u+(x-u))+(Q-1-x) := by
    have h₁ : Q-1+1=Q := by omega
    have h₂ : x-u+u=x := by omega
    have h₃ : Q-1-x+x+1=Q := by omega
    have h₄ : c*n-1+1=c*n := by omega
    nlinarith [congrArg (fun z : ℕ => (n*c)*z) h₁,
      congrArg (fun z : ℕ => Q*z) h₂, congrArg (fun z : ℕ => Q*z) hdec,
      congrArg (fun z : ℕ => Q*z) h₄]
  change digitSum (n*(c*(Q-1))) = _
  rw [hcut, ds_block k _ _ hlow, ds_block k _ _ hxr, hsmall]
  have hnb := no_borrow hxu
  change digitSum (Q-1-x) + digitSum x = _ at hcomp
  omega

/-- For all blocks of nines and all t in the first block, the digit sum
of t times the block is its full digit sum. -/
private lemma nines (k t : ℕ) (ht : 0 < t) (h : t ≤ 10^k) :
    digitSum (t*(10^k-1)) = 9*k := by
  let Q := 10^k
  change t ≤ Q at h
  have h0 : 0<Q := pow_pos (by decide) _
  have hcut : t*(Q-1) = Q*(t-1)+(Q-1-(t-1)) := by
    have h₁ : Q-1+1=Q := by omega
    have h₂ : t-1+1=t := by omega
    have h₃ : Q-1-(t-1)+(t-1)+1=Q := by omega
    nlinarith [congrArg (fun z : ℕ => t*z) h₁, congrArg (fun z : ℕ => Q*z) h₂]
  change digitSum (t*(Q-1)) = _
  rw [hcut,ds_block k _ _ (show Q-1-(t-1)<Q by omega)]
  exact (Nat.add_comm _ _).trans (ds_complement k (t-1) (by change t-1<Q; omega))

private lemma at_succ (k c : ℕ) (hc : c=2 ∨ c=5) (hk : 0 < k) :
    digitSum ((10^k+1)*(c*(10^k-1))) = 9*(k+k) := by
  have hQ : 10 ≤ 10^k := by simpa using (Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) hk)
  have hQ2 : 10 ≤ 10^(k+k) := hQ.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : 10^k-1+1=10^k := by omega
  have h₂ : 10^(k+k)-1+1=10^(k+k) := by omega
  have e : (10^k+1)*(c*(10^k-1))=c*(10^(k+k)-1) := by
    rw [pow_add] at h₂ ⊢
    nlinarith [congrArg (fun z : ℕ => c*(10^k+1)*z) h₁,
      congrArg (fun z : ℕ => c*z) h₂]
  rw [e]
  exact nines _ _ (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> omega)

/-- Expand (Q+j)c(Q-1) into two blocks after borrowing one Q. -/
private lemma probe (k c j : ℕ) (hQ : c*j ≤ 10^k) (hc : 0 < c) (hj : 2 ≤ j) :
    digitSum ((10^k+j)*(c*(10^k-1))) + digitSum (c*j-1) =
      9*k + digitSum c + digitSum (c*j-c-1) := by
  let Q := 10^k
  change c*j ≤ Q at hQ
  have hQ0 : 0 < Q := pow_pos (by decide) _
  have hcj : c+c ≤ c*j := by simpa [Nat.mul_two] using Nat.mul_le_mul_left c hj
  have hhi : c*j-c-1 < Q := by omega
  have hlo : Q-c*j < Q := by omega
  have cut : (Q+j)*(c*(Q-1)) = Q*(Q*c+(c*j-c-1))+(Q-c*j) := by
    have h₁ : Q-1+1=Q := by omega
    have h₂ : c*j-c-1 + c + 1 = c*j := by omega
    have h₃ : Q-c*j+c*j=Q := by omega
    nlinarith [congrArg (fun z : ℕ => ((Q+j)*c)*z) h₁, congrArg (fun z : ℕ => Q*z) h₂]
  change digitSum ((Q+j)*(c*(Q-1))) + _ = _
  rw [cut, ds_block k _ _ hlo, ds_block k _ _ hhi]
  have hcomp := ds_complement k (c*j-1) (show c*j-1<Q by omega)
  have hdiff : Q-1-(c*j-1)=Q-c*j := by omega
  change digitSum (Q-1-(c*j-1)) + _ = _ at hcomp
  rw [hdiff] at hcomp
  omega

/-- The first multiplier that distinguishes 2(Q-1) and 5(Q-1)
is exactly Q+3, where Q=10^k and k is positive. -/
theorem first_witness (k : ℕ) (hk : 0 < k) :
    IsLeast {n : ℕ | 0<n ∧ digitSum (n*(2*(10^k-1))) ≠ digitSum (n*(5*(10^k-1)))} (10^k+3) := by
  have hQ : 10 ≤ 10^k := by simpa using (Nat.pow_le_pow_right (n:=10) (i:=1) (by decide) hk)
  have hsmall : digitSum 1=1 ∧ digitSum 2=2 ∧ digitSum 3=3 ∧ digitSum 4=4 ∧
      digitSum 5=5 ∧ digitSum 9=9 ∧ digitSum 14=5 := by decide
  obtain ⟨h1,h2,h3,h4,h5,h9,h14⟩ := hsmall
  constructor
  · refine ⟨by omega, ?_⟩
    by_cases hk1 : k=1
    · subst k
      decide
    have hQ':100≤10^k := by simpa using (Nat.pow_le_pow_right (n:=10) (i:=2) (by decide) (show 2≤k by omega))
    have hp := probe k 2 3 (by omega) (by decide) (by decide)
    have hq := probe k 5 3 (by omega) (by decide) (by decide)
    norm_num only [Nat.reduceMul, Nat.reduceSub, h1,h2,h3,h4,h5,h9,h14] at hp hq
    omega
  · intro n hn
    obtain ⟨hn0,hd⟩ := hn
    by_contra! hlt
    rcases (show n≤10^k ∨ n=10^k+1 ∨ n=10^k+2 by omega) with h|rfl|rfl
    · exact hd ((plateau k 2 n hk (Or.inl rfl) hn0 h).trans (plateau k 5 n hk (Or.inr rfl) hn0 h).symm)
    · exact hd ((at_succ k 2 (Or.inl rfl) hk).trans (at_succ k 5 (Or.inr rfl) hk).symm)
    · have hp := probe k 2 2 (by omega) (by decide) (by decide)
      have hq := probe k 5 2 (by omega) (by decide) (by decide)
      norm_num only [Nat.reduceMul, Nat.reduceSub, h1,h2,h3,h4,h5,h9,h14] at hp hq
      omega

/-- A block decomposition valid for every positive multiplier m.
The departure from 9k equals the loss by carries in adding u and m-1-u. -/
theorem nines_identity (k m : ℕ) (hm : 0 < m) :
    let Q := 10^k
    let u := (m-1)/Q
    digitSum (m*(Q-1)) + digitSum (m-1) =
      9*k + digitSum u + digitSum (m-1-u) := by
  let Q := 10^k
  let u := (m-1)/Q
  let x := (m-1)%Q
  change digitSum (m*(Q-1)) + digitSum (m-1) = 9*k+digitSum u+digitSum (m-1-u)
  have hQ : 0<Q := pow_pos (by decide) _
  have hx : x<Q := Nat.mod_lt _ hQ
  have hdec : Q*u+x=m-1 := by simpa [u,x] using Nat.div_add_mod (m-1) Q
  have hu : u≤ m-1 := Nat.div_le_self _ _
  have hcut : m*(Q-1)=Q*(m-1-u)+(Q-1-x) := by
    have h₁ : Q-1+1=Q := by omega
    have h₂ : m-1+1=m := by omega
    have h₃ : m-1-u+u=m-1 := by omega
    have h₄ : Q-1-x+x+1=Q := by omega
    nlinarith [congrArg (fun z : ℕ => m*z) h₁, congrArg (fun z : ℕ => Q*z) h₂,
      congrArg (fun z : ℕ => Q*z) h₃]
  have hl : Q-1-x<Q := by omega
  have hd := ds_block k u x hx
  change digitSum (Q*u+x)=digitSum u+digitSum x at hd
  rw [hdec] at hd
  rw [hcut,ds_block k _ _ hl,hd]
  have hcomp := ds_complement k x hx
  change digitSum (Q-1-x) + digitSum x = 9*k at hcomp
  omega

/-- Throughout 1 ≤ m ≤ 10Q, the bottom digit alone decides whether the
product by the k-digit block of nines retains digit sum 9k. -/
theorem nines_plateau_iff (k m : ℕ) (hm : 0 < m) (hmQ : m≤10*10^k) :
    digitSum (m*(10^k-1)) = 9*k ↔ (m-1)/10^k ≤ (m-1)%10 := by
  let Q := 10^k
  let u := (m-1)/Q
  have hQ : 0<Q := pow_pos (by decide) _
  have hu : u < 10 := by
    change (m-1)/Q < 10
    apply (Nat.div_lt_iff_lt_mul hQ).2
    change m≤10*Q at hmQ
    omega
  have hd := nines_identity k m hm
  change digitSum (m*(Q-1)) + digitSum (m-1) = 9*k+digitSum u+digitSum (m-1-u) at hd
  rw [ds_small u hu] at hd
  change digitSum (m*(Q-1)) = 9*k ↔ u ≤ (m-1)%10
  constructor
  · intro hp
    by_contra! h
    have hum : u≤ m-1 := Nat.div_le_self _ _
    have hrem : 10≤(m-1-u)%10+u := by omega
    have hc := ds_carry (m-1-u) u hu hrem
    rw [Nat.sub_add_cancel hum] at hc
    omega
  · intro h
    have hh := no_borrow h
    omega

/-- For the nine probes n=Q-t near the end of a decimal block, the
plateau criterion reduces to a test of two one-digit integers. -/
private theorem tail_probe (k c t : ℕ) (hk : 2≤k) (hc₀ : 1≤c) (hc : c≤9) (ht : t≤9) :
    digitSum ((10^k-t)*(c*(10^k-1))) = 9*k ↔ c + c*t%10 ≤ 10 := by
  let Q := 10^k
  let m := c*(Q-t)
  have hQ : 100≤Q := by
    dsimp [Q]
    simpa using (Nat.pow_le_pow_right (n:=10) (i:=2) (by decide) hk)
  have hct : c*t≤81 := (Nat.mul_le_mul hc ht)
  have hqt : Q-t+t=Q := by omega
  have hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm : m+c*t=c*Q := by
    change c*(Q-t)+c*t=c*Q
    rw [← Nat.mul_add,hqt]
  have hmQ : m≤10*Q := le_trans (by omega : m≤c*Q) (Nat.mul_le_mul_right Q (by omega))
  have hmul : (Q-t)*(c*(Q-1))=m*(Q-1) := by dsimp [m]; ring
  have hqdec : c-1+1=c := by omega
  have hs : (m-1)/Q=c-1 := by
    apply Nat.div_eq_of_lt_le <;> nlinarith [congrArg (fun z : ℕ => z*Q) hqdec,
      (show m-1+1=m by omega)]
  have h10 : 10∣Q := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    exact ⟨10^r,by simp [Q,pow_succ,Nat.mul_comm]⟩
  have hmod : (m-1)%10 + c*t%10 = 9 := by
    have hdiv : 10 ∣ c*Q := dvd_mul_of_dvd_right h10 c
    omega
  change digitSum ((Q-t)*(c*(Q-1)))=9*k ↔ _
  rw [hmul, nines_plateau_iff k m hm0 hmQ]
  change (m-1)/Q≤(m-1)%10 ↔ _
  rw [hs]
  omega

private theorem distinguish_residues :
    ∀ c d : Fin 10, 2≤c.val → c.val<d.val → (c.val≠2 ∨ d.val≠5) →
      ∃ t : Fin 10, ¬ ((c.val+c.val*t.val%10≤10) ↔ (d.val+d.val*t.val%10≤10)) := by
  decide +kernel

/-- All 28 pairs of distinct nonzero single-digit scalings 2,...,9 are
settled for every Q=10^k with k≥2. Outside (2,5), a witness appears
among Q-9,...,Q. The exceptional pair is solved by first_witness. -/
theorem all_scaled_pairs (k c d : ℕ) (hk : 2≤k) (hc : 2≤c) (hcd : c<d) (hd : d≤9) :
    ∃ n : ℕ, 0<n ∧ n<d*(10^k-1) ∧
      digitSum (n*(c*(10^k-1))) ≠ digitSum (n*(d*(10^k-1))) := by
  let Q := 10^k
  have hQ : 100≤Q := by
    dsimp [Q]
    simpa using (Nat.pow_le_pow_right (n:=10) (i:=2) (by decide) hk)
  have hb : Q+3<d*(Q-1) := by
    have hpos := Nat.mul_le_mul_right (Q-1) (show 3≤d by omega)
    omega
  by_cases hspec : c=2 ∧ d=5
  · obtain ⟨rfl,rfl⟩ := hspec
    have hf := (first_witness k (by omega)).1
    exact ⟨Q+3,hf.1,hb,hf.2⟩
  · have hdiff : c≠2 ∨ d≠5 := by tauto
    obtain ⟨t,ht⟩ := distinguish_residues ⟨c,by omega⟩ ⟨d,by omega⟩ hc hcd hdiff
    have hh := t.isLt
    have hP := tail_probe k c t hk (by omega) (by omega) (by omega)
    have hR := tail_probe k d t hk (by omega) hd (by omega)
    refine ⟨Q-t,by omega, (show Q-t < d*(Q-1) by omega), ?_⟩
    intro he
    apply ht
    change (c+c*t.val%10≤10) ↔ (d+d*t.val%10≤10)
    rw [←hP,←hR]
    exact he ▸ Iff.rfl

end DigitSumFirst
#print axioms DigitSumFirst.first_witness
#print axioms DigitSumFirst.nines_plateau_iff
#print axioms DigitSumFirst.all_scaled_pairs
