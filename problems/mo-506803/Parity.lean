import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/- An elementary necessary congruence for primitive solutions.
   The proof uses quadratic reciprocity for -2 and integer arithmetic. -/
namespace NakaoParity

def Good (n : ℕ) : Prop := n % 8 = 1 ∨ n % 8 = 3

lemma good_mul {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a*b) := by
  unfold Good at *
  rw [Nat.mul_mod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] <;> decide

lemma good_square {p : ℕ} (hp : p % 2 = 1) : Good (p^2) := by
  unfold Good
  rw [sq, Nat.mul_mod]
  rcases show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega with h|h|h|h <;> rw [h] <;> decide

lemma all_good (m : ℕ) (hm : 0 < m) (h : ∀ p : ℕ, Nat.Prime p → p ∣ m → Good p) :
    Good m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m; exact Or.inl rfl
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hg := h p hp hd
    obtain ⟨k,hk⟩ := hd
    subst m
    have hpos : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hm)
    have hlt : k < p*k := by nlinarith [hp.two_le]
    exact good_mul hg (ih k hlt hpos (fun q hq hqk =>
      h q hq (dvd_mul_of_dvd_right hqk p)))

lemma inert {p x y : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2) (hb : ¬ Good p)
    (hd : p ∣ x^2 + 2*y^2) : p ∣ x ∧ p ∣ y := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    apply hb
    apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
    refine ⟨(x : ZMod p) / y, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h)]
    linear_combination -he
  rw [hy] at he
  simp at he
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp he,(ZMod.natCast_eq_zero_iff _ _).mp hy⟩

lemma norm_factor (m r x y : ℕ) (hm : m % 2 = 1) (he : m*r = x^2+2*y^2)
    (hsep : ∀ p : ℕ, Nat.Prime p → ¬ Good p → p ∣ m → ¬ p ∣ r) : Good m := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hall : ∀ p : ℕ, Nat.Prime p → p ∣ m → Good p
    · exact all_good m (by omega) hall
    push Not at hall
    obtain ⟨p,hp,hpm,hb⟩ := hall
    have h2 : p ≠ 2 := by rintro rfl; omega
    have hr := hsep p hp hb hpm
    obtain ⟨hx,hy⟩ := inert hp h2 hb
      (show p ∣ x^2+2*y^2 from he ▸ dvd_mul_of_dvd_left hpm r)
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb'⟩ := hy
    obtain ⟨k,hk⟩ := hpm
    subst x y m
    have e : k*r = p*(a^2+2*b^2) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, he]
      ring
    have hpk : p ∣ k := (hp.dvd_mul.mp (show p ∣ k*r by rw [e]; exact dvd_mul_right _ _)).resolve_right hr
    obtain ⟨l,hl⟩ := hpk
    subst k
    have hpos : 0 < l := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hm)
    have hlt : l < p*(p*l) := by
      have h' : l < p*l := by nlinarith [hp.two_le]
      nlinarith [hp.two_le]
    have hl2 : l % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod p l] at hm
      rw [hp.mod_two_eq_one_iff_ne_two.mpr h2] at hm
      simpa using hm
    have e' : l*r = a^2+2*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← mul_assoc])
    have g := ih l hlt a b hl2 e' (fun q hq hbad hdl =>
      hsep q hq hbad (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdl p) p))
    rw [← mul_assoc, ← sq]
    exact good_mul (good_square (hp.mod_two_eq_one_iff_ne_two.mpr h2)) g


lemma odd_sq {v : ℕ} (hv : v % 2 = 1) : v^2 % 8 = 1 := by
  rw [sq, Nat.mul_mod]
  rcases show v%8=1 ∨ v%8=3 ∨ v%8=5 ∨ v%8=7 by omega with h|h|h|h <;> rw [h]

lemma odd_fourth {v : ℕ} (hv : v % 2 = 1) : (v^4 + 1) % 32 = (2 * v^2) % 32 := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, v^2 = 1+8*t := ⟨v^2/8, by have := odd_sq hv; omega⟩
  rw [show v^4=(v^2)^2 by ring, ht]
  rw [show (1+8*t)^2+1=2*(1+8*t)+64*t^2 by ring]
  omega

lemma even_fourth {v : ℕ} (hv : v % 2 = 0) : v^4 % 32 = (8*v) % 32 := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, v=2*t := ⟨v/2, by omega⟩
  rw [ht, mul_pow, show (2:ℕ)^4=16 by decide, show 8*(2*t)=16*t by ring]
  have h : t^4 % 2 = t % 2 := by
    rw [Nat.pow_mod]
    rcases show t%2=0 ∨ t%2=1 by omega with h|h <;> rw [h]
  omega

lemma final_residue {u a b c m : ℕ} (hu : u%2=1) (ha : a%2=1)
    (hb : b%2=1) (hc : c%2=0) (eq : a^4+b^4+c^4=2*u^2)
    (e : 2*m+a^2=2*u+b^2) (g : Good m) : (c+1)%4=u%4 := by
  have ha4 := odd_fourth ha
  have hb4 := odd_fourth hb
  have hc4 := even_fourth hc
  have ha2 := odd_sq ha
  have hb2 := odd_sq hb
  have step : (2*m+1+4*c)%16=(2*u+u^2)%16 := by omega
  have sq16 : u^2 % 16 = (u%16 * (u%16))%16 := by rw [sq, Nat.mul_mod]
  unfold Good at g
  rcases show u%16=1 ∨ u%16=3 ∨ u%16=5 ∨ u%16=7 ∨ u%16=9 ∨ u%16=11 ∨ u%16=13 ∨ u%16=15 by omega with h|h|h|h|h|h|h|h <;> rw [h] at sq16 <;> omega

lemma separated {u a b c m r p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (hg : ¬ Good p)
    (e : 2*m+a^2=2*u+b^2) (f : r+b^2=2*u+a^2)
    (norm : m*(2*r)=(a^2+b^2)^2+2*(c^2)^2)
    (prim : p ∣ a → p ∣ b → p ∣ c → False) (hm : p ∣ m) (hr : p ∣ 2*r) : False := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hn : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have nz : (2 : ZMod p) ≠ 0 := by
    have hh := mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    simpa using hh
  obtain ⟨hx,hy⟩ := inert hp h2 hg
    (show p ∣ (a^2+b^2)^2+2*(c^2)^2 by rw [← norm]; exact dvd_mul_of_dvd_left hm _)
  have hm' := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  have hr' := (ZMod.natCast_eq_zero_iff _ _).mpr ((hp.dvd_mul.mp hr).resolve_left hn)
  have hx' := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  have ee := congrArg (fun i : ℕ => (i : ZMod p)) e
  have ff := congrArg (fun i : ℕ => (i : ZMod p)) f
  push_cast at ee ff hx'
  have hza : (2 : ZMod p)^2*(a:ZMod p)^2=0 := by
    linear_combination ee - ff + 2*hx' - 2*hm' + hr'
  have va : (a : ZMod p) = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp hza).resolve_left (pow_ne_zero 2 nz))
  rw [va] at hx'
  simp at hx'
  exact prim ((ZMod.natCast_eq_zero_iff _ _).mp va)
    ((ZMod.natCast_eq_zero_iff _ _).mp hx') (hp.dvd_of_dvd_pow hy)

/-- For two odd coordinates and one even one, every primitive solution
    satisfies the 2-adic restriction obtained by the quaternion evaluation. -/
theorem necessary {u a b c : ℕ} (hu : u%2=1) (ha : a%2=1)
    (hb : b%2=1) (hc : c%2=0) (eq : a^4+b^4+c^4=2*u^2)
    (prim : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∣ b → p ∣ c → False) :
    (c+1)%4=u%4 := by
  have ha2 := odd_sq ha
  have hb2 := odd_sq hb
  have la : a^2 ≤ 2*u := by nlinarith [Nat.zero_le (b^4),Nat.zero_le (c^4)]
  have lb : b^2 ≤ 2*u := by nlinarith [Nat.zero_le (a^4),Nat.zero_le (c^4)]
  let m := (2*u+b^2-a^2)/2
  let r := 2*u+a^2-b^2
  have e : 2*m+a^2=2*u+b^2 := by unfold m; omega
  have f : r+b^2=2*u+a^2 := by unfold r; omega
  have hm : m%2=1 := by omega
  have norm : m*(2*r)=(a^2+b^2)^2+2*(c^2)^2 := by
    zify at e f eq ⊢
    linear_combination (r : ℤ)*e + (2*(u:ℤ)-(a:ℤ)^2+(b:ℤ)^2)*f - 2*eq
  apply final_residue hu ha hb hc eq e
  apply norm_factor _ _ _ _ hm norm
  intro p hp hg hpm hpr
  have h2 : p ≠ 2 := by rintro rfl; omega
  exact separated hp h2 hg e f norm (prim p hp) hpm hpr

theorem for_quartic {n a b c d : ℕ} (hn : n%2=1) (hd : d%2=1)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=0) (eq : a^4+b^4+c^4=2*n^2*d^4)
    (prim : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∣ b → p ∣ c → False) :
    (c+1)%4=n%4 := by
  have h : (n*d^2)%4=n%4 := by
    have hd4 : d^2%4=1 := by have := odd_sq hd; omega
    rw [Nat.mul_mod,hd4,mul_one,Nat.mod_mod]
  have h2 : (n*d^2)%2=1 := by omega
  rw [← h]
  exact necessary h2 ha hb hc (eq.trans (by ring)) prim


lemma fourth_mod (v : ℕ) : v^4%16 = v%2 := by
  rcases show v%2=0 ∨ v%2=1 by omega with h|h
  · have := even_fourth h
    omega
  · have := odd_fourth h
    have := odd_sq h
    omega

/-- In primitive coordinates, the only even entry among a,b,c determines
    n modulo 4. The statement is symmetric up to naming that entry c. -/
theorem primitive_quartic {n a b c d : ℕ} (hs : Squarefree n) (hn : n%2=1)
    (eq : a^4+b^4+c^4=2*n^2*d^4)
    (prim : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False) :
    d%2=1 ∧ a%2+b%2+c%2=2 ∧ (c%2=0 → (c+1)%4=n%4) := by
  have ha4 := fourth_mod a
  have hb4 := fourth_mod b
  have hc4 := fourth_mod c
  have hd4 := fourth_mod d
  have hn2 := odd_sq hn
  have key : (a^4+b^4+c^4)%16 = (2*(n^2%16)*(d%2))%16 := by
    rw [eq,Nat.mul_mod,hd4,Nat.mul_mod 2 (n^2)]
    rw [show (2:ℕ)%16=2 from rfl, Nat.mod_mul_mod]
  have hd : d%2=1 := by
    by_contra h
    have hz : d%2=0 := by omega
    rw [hz,mul_zero] at key
    exact prim 2 Nat.prime_two (by omega) (by omega) (by omega) (by omega)
  have counts : a%2+b%2+c%2=2 := by rw [hd,mul_one] at key; omega
  refine ⟨hd, counts, fun hc => for_quartic hn hd (by omega) (by omega) hc eq ?_⟩
  intro p hp hpa hpb hpc
  have h2 : ¬p∣2 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    omega
  have hpd := prim p hp hpa hpb hpc
  have dvd : p^4 ∣ n^2*(2*d^4) := by
    rw [show n^2*(2*d^4)=2*n^2*d^4 by ring, ← eq]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hpa 4) (pow_dvd_pow_of_dvd hpb 4))
      (pow_dvd_pow_of_dvd hpc 4)
  have hcop : Nat.Coprime p (2*d^4) :=
    (hp.coprime_iff_not_dvd.mpr h2).mul_right
      ((hp.coprime_iff_not_dvd.mpr hpd).pow_right _)
  have hpn : p^4 ∣ n^2 := (hcop.pow_left 4).dvd_of_dvd_mul_right dvd
  have h1 : p ∣ n := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by decide : 4 ≠ 0)) hpn)
  obtain ⟨k,hk⟩ := h1
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  rw [hk, mul_pow, show p^4=p^2*p^2 by ring] at hpn
  have hpk2 : p^2 ∣ k^2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hpn
  have hpk : p ∣ k := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpk2)
  rw [hk]
  exact mul_dvd_mul_left p hpk

end NakaoParity
#print axioms NakaoParity.primitive_quartic
