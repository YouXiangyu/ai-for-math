import Mathlib.Tactic.Ring

/-! A finite dyadic obstruction to a simultaneous second quadratic change.
The coefficient basis is (1, zeta, zeta^2, zeta^3), zeta^4 = -1. -/
namespace NakaoDyadic

def re (a b c d : ℤ) := a^2-c^2-2*b*d
def im (a b c d : ℤ) := b^2-d^2+2*a*c
def dif (a b c d : ℤ) := 2*(a*d+b*c-a*b+c*d)

def facts (a b c d x y t : ℤ) : Prop :=
  (x%4=0 → y%4=0 → a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0) ∧
  (x%4=2 → y%4=0 → t%8=0 ∧
    (y%16=0 → (t%16=0 ↔ x%16=2 ∨ x%16=14)))

instance decFacts (a b c d x y t : ℤ) : Decidable (facts a b c d x y t) := by
  unfold facts
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma table : ∀ i j k l : Fin 8,
    let a : ℤ := i.val
    let b : ℤ := j.val
    let c : ℤ := k.val
    let d : ℤ := l.val
    facts a b c d (re a b c d) (im a b c d) (dif a b c d) := by
  decide +kernel

lemma representative (x : ℤ) : ∃ i : Fin 8, ∃ u : ℤ, x = (i.val:ℤ)+8*u := by
  refine ⟨⟨(x%8).toNat,by omega⟩,x/8,?_⟩
  dsimp
  omega

lemma bits (a b c d : ℤ) : facts a b c d (re a b c d) (im a b c d) (dif a b c d) := by
  obtain ⟨i,e,rfl⟩ := representative a
  obtain ⟨j,f,rfl⟩ := representative b
  obtain ⟨k,g,rfl⟩ := representative c
  obtain ⟨l,h,rfl⟩ := representative d
  let a : ℤ := i.val
  let b : ℤ := j.val
  let c : ℤ := k.val
  let d : ℤ := l.val
  have ht : facts a b c d (re a b c d) (im a b c d) (dif a b c d) := table i j k l
  have hx : re (a+8*e) (b+8*f) (c+8*g) (d+8*h) =
      re a b c d + 16*(a*e+4*e^2-c*g-4*g^2-b*h-f*d-8*f*h) := by unfold re; ring
  have hy : im (a+8*e) (b+8*f) (c+8*g) (d+8*h) =
      im a b c d + 16*(b*f+4*f^2-d*h-4*h^2+a*g+e*c+8*e*g) := by unfold im; ring
  have hz : dif (a+8*e) (b+8*f) (c+8*g) (d+8*h) =
      dif a b c d + 16*(a*h+e*d+8*e*h + b*g+f*c+8*f*g -
       (a*f+e*b+8*e*f) + c*h+g*d+8*g*h) := by unfold dif; ring
  unfold facts at ht ⊢
  dsimp [a,b,c,d] at hx hy hz ht
  rw [hx,hy,hz]
  omega

lemma halve (a b c d : ℤ) (hx : re a b c d % 4 = 0) (hy : im a b c d % 4 = 0) :
    ∃ e f g h : ℤ, a=2*e ∧ b=2*f ∧ c=2*g ∧ d=2*h := by
  obtain ⟨ha,hb,hc,hd⟩ := (bits a b c d).1 hx hy
  exact ⟨a/2,b/2,c/2,d/2,by omega,by omega,by omega,by omega⟩

lemma redouble (a b c d : ℤ) :
    re (2*a) (2*b) (2*c) (2*d) = 4*re a b c d ∧
    im (2*a) (2*b) (2*c) (2*d) = 4*im a b c d ∧
    dif (2*a) (2*b) (2*c) (2*d) = 4*dif a b c d ∧
    2*((2*a)*(2*b)-(2*c)*(2*d)) = 8*(a*b-c*d) := by
  unfold re im dif
  refine ⟨?_,?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 2400000 in
/-- Necessary coordinate congruences for the K and G square conditions.
    The second linear coefficient of G is not even needed. -/
theorem incompatible (A B C a b c d e f g h : ℤ)
    (prim : A%2≠0 ∨ B%2≠0 ∨ C%2≠0)
    (kx : (re a b c d-8*A)%64=0)
    (ky : (im a b c d-28*B)%64=0)
    (kt : (dif a b c d-18*B)%64=0)
    (kl : (2*(a*b-c*d)-(-9*A+23*B+C))%64=0)
    (gx : (re e f g h-40*A)%64=0)
    (gy : (im e f g h-44*B)%64=0)
    (gt : (dif e f g h+30*B)%64=0) : False := by
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := halve a b c d (by omega) (by omega)
  obtain ⟨rx,ry,rt,rl⟩ := redouble a b c d
  rw [rx] at kx
  rw [ry] at ky
  rw [rt] at kt
  rw [rl] at kl
  have hev : dif a b c d % 2 = 0 := by unfold dif; omega
  have hB : B%4=0 := by omega
  have hA : A%2=1 := by omega
  obtain ⟨hdif,hcriterion⟩ := (bits a b c d).2 (by omega) (by omega)
  have hB' : B%16=0 := by omega
  have hK := hcriterion (by omega)
  obtain ⟨e,f,g,h,rfl,rfl,rfl,rfl⟩ := halve e f g h (by omega) (by omega)
  obtain ⟨sx,sy,st,_⟩ := redouble e f g h
  rw [sx] at gx
  rw [sy] at gy
  rw [st] at gt
  have hG := ((bits e f g h).2 (by omega) (by omega)).2 (by omega)
  have same : dif a b c d%16 = dif e f g h%16 := by omega
  have xK : re a b c d%16=2*(A%8) := by omega
  have xG : re e f g h%16=(10*(A%8))%16 := by omega
  rw [same, xK] at hK
  rw [xG] at hG
  have contra (q j : ℤ) (odd : q%2=1) (small : 0 ≤ q ∧ q < 8)
      (h : j=0 ↔ 2*q=2 ∨ 2*q=14)
      (h' : j=0 ↔ (10*q)%16=2 ∨ (10*q)%16=14) : False := by
    rcases show q=1 ∨ q=3 ∨ q=5 ∨ q=7 by omega with rfl|rfl|rfl|rfl <;> omega
  exact contra (A%8) (dif e f g h%16) (by omega) (by omega) hK hG

end NakaoDyadic
#print axioms NakaoDyadic.incompatible
