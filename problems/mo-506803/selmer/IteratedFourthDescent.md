# Repeated fourth descent with locally square prime multipliers

We use the original slope-three fibre and the notation of [FourthDescentFamily.md](FourthDescentFamily.md). This note proves a family of soluble coefficients with arbitrarily large ordinary two-Selmer dimension **on the fibre used to certify the points**. It also gives a concrete reason that rational points on multiplied coefficients over fully matching old local data cannot in general be descended on the same fibre.

**Theorem.** Start with $n_0=154187=11\cdot107\cdot131$. For each $j\ge0$, after any successful prefix there is a positive-natural-density set of fresh primes $\ell_{j+1}$, each a square at all old bad places, for which the prefix can be extended. Writing $n_j=n_0\prod_{i=1}^j\ell_i$, the following assertions hold at every stage:
$$
 \dim\operatorname{Sel}_2(E_{n_j})=5+2j,\quad
 \dim\operatorname{rad}\langle\ ,\ \rangle_{n_j}=3,\quad
 \operatorname{rank}E_{n_j}(\mathbf Q)=1,\quad
 \dim\mathrm{Sha}(E_{n_j})[2]=2+2j .
$$
The target $\alpha=(-51,3)$ lies in the radical and comes from a rational point. Hence $A^4+B^4+C^4=2n_j^2D^4$ has an integral solution with $D\ne0$. At every stage one can avoid any additional finite set of primes. This is a recursive choice of primes with a positive density at each fixed stage. No uniform count over growing prefixes is claimed.

There is a related result for **every** prime $p_0>107$ satisfying (1) of the companion note, without its three fourth-descent residue conditions. Starting instead at $n_0=1177p_0$, a positive density of completely locally square fresh primes makes the *first multiplied fibre* satisfy the displayed conclusions at $j=1$, and it can then be extended in exactly the same way. The unmultiplied fibre need not have a rational point. In fact it is everywhere locally soluble with no rational point when $p_0=827$, even though the multiplied fibres supplied by this theorem do have rational points.

For the statements converting the radical into Mordell–Weil and rational points, the external input is [Colliot-Thélène–Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6), using the recent low-corank BSD preprint. The elementary local computations and the fixed-field governing arguments are separate from that input.

## 1. A commutator form which can be imposed at a fresh prime

Let $S$ be the current bad support together with $2,\infty$ and let $W=\operatorname{Sel}_2(E)$ for a rational elliptic curve with full rational two-torsion and Kummer coordinates $(a_F,b_F)$ for $F\in W$. Let $K$ be the multiquadratic field of all signed $S$-unit square classes. If a new prime $\ell$ splits in $K$, the normalized space on $E^{(\ell)}$, after clearing the two new root valuation bits, is precisely $W$ by [the direct-sum formula](FixedFibreTransfer.md). In particular even the old root images may be used as fixed global cohomology classes on the normalized space.

For each pair of members of a basis of $W$ choose a governing field from [Smith, Theorem 3.2 and Lemma 3.1](https://arxiv.org/pdf/1607.07860#page=13). Take their compositum with $K$, denoted by $L$. If the theorem says the pairing is constant, one need not adjoin a quadratic extension for that pair. Each remaining extension after base change to $K$ has degree at most two. The group $\operatorname{Gal}(L/K)$ is central in $\operatorname{Gal}(L/\mathbf Q)$: on each governing field it acts through the kernel of a central double cover of an elementary abelian Galois group, and it acts trivially on $K$.

Take any two involution characters on the **coordinate space**, by which we mean any $\sigma,\tau\in\operatorname{Gal}(K/\mathbf Q)$. A square class $a$ can be evaluated on them as the bits $\chi_a(\sigma),\chi_a(\tau)$. Choose arbitrary lifts to $\operatorname{Gal}(L/\mathbf Q)$. Their commutator gives the following change of the Cassels pairing on $W$:
$$
 \Delta_{\sigma,\tau}(F,G)=
 \big(\chi_{a_F}\wedge\chi_{b_G}+\chi_{b_F}\wedge\chi_{a_G}\big)(\sigma,\tau).
 \tag{1}
$$
Indeed a governing cochain has coboundary $F\cup G$, obtained by the Weil pairing, and evaluation on a commutator antisymmetrizes that coboundary. Changes of cochain by characters do not affect this calculation. If the cup product is alternating in Smith's terminology it has zero commutator form, consistently with the constant pairing. Since the central values add, any sum of (1) is prescribed by a product of commutators.

By Chebotarev, a positive density of fresh primes has this chosen central Frobenius element. It splits in $K$ and is a square at all old places. Apply Smith's variation formula with twists $1,\ell$. Above $\ell$ the old classes vanish, and a prime ideal above it of residue degree one has norm $\ell$. Thus the change on every basis pair is exactly the prescribed commutator value. This is only a fixed finite extension at each stage. For $r=\dim W$ a lower bound for the density of this one central class is $1/([K:\mathbf Q]\,2^{\binom r2})$.

## 2. Extension of a successful prefix

Fix the initial five basis pairs, in the order
$$
 F_1=(-187,107),\quad F_2=(33,321),\quad F_3=(1,1177),\quad
 T_0=(34,2n_0),\quad T_1=(-2n_0,2).
 \tag{2}
$$
The last two are the root images for the original coefficient, written up to rational squares. The companion note proves that the target is $\alpha=F_1+F_2$, and gives the baseline radical at $p_0=131$. Because subsequent primes are locally square everywhere on the preceding bad support, the ordinary two-Selmer group at stage $j$ has the basis (2) plus
$$
       P_i=(\ell_i,1),\qquad Q_i=(1,\ell_i),\qquad 1\le i\le j .
$$
The actual root images at stage $j$ are
$$
       T_0^{(j)}=T_0+\sum_i Q_i,\qquad T_1^{(j)}=T_1+\sum_i P_i .
$$
This follows immediately from their formulas, since the first component of $R_0$ and the second of $R_1$ are unchanged modulo squares.

Suppose the old radical is exactly $\langle\alpha,T_0^{(j)},T_1^{(j)}\rangle$. In the multiquadratic field on the independent generators $-1,2,3,11,17,107,p_0,\ell_1,\ldots,\ell_j$, take $\sigma$ that negates only $\sqrt{p_0}$ and $\tau$ that negates only $\sqrt{-1}$ and $\sqrt{17}$. In particular both fix all the new generator square roots. They annihilate all the characters in $F_1,F_2,F_3$ and in the added pure pairs. On the two initial root pairs their evaluations, as vectors of two bits in the given order, are
$$
 \begin{array}{c|cc}
   &T_0&T_1\\\hline
 \sigma &(0,1)&(1,0)\\
 \tau   &(1,0)&(1,0)
 \end{array}
$$
Consequently (1) vanishes on every basis pair except $(T_0,T_1)$, where it is one. In effect it adds $u\wedge v$, where $u,v$ are the dual functionals of the old $T_0,T_1$ coordinates in the structural basis.

The perturbed form on the normalized space has radical exactly $\langle\alpha\rangle$. For if $x$ is in its radical, evaluate the perturbed pairing against the two elements $T_0^{(j)},T_1^{(j)}$ of the old radical. This forces $u(x)=v(x)=0$, since these two elements have independently normalized old $T_0,T_1$ coordinates. Now the unperturbed form annihilates $x$ too, and the intersection of its radical with these two kernels is precisely $\langle\alpha\rangle$. The reverse inclusion is immediate. Restoring the two new rational root images gives a three-dimensional full radical. The direct-sum formula adds two to the ordinary dimension. Corollary 1.3(i) gives the assertions, and the two-descent exact sequence gives the displayed dimension of $\mathrm{Sha}[2]$. This proves the induction.

## 3. Starting even when the unmultiplied covering has no rational point

We give all details of the first step for any $p_0$ in the local class (1) of the companion note. On the initial normalized space $\langle F_1,F_2,F_3\rangle$ write the three old pairing bits as $b_{12},b_{13},b_{23}$. They can be computed from the three radicals of that note, but their values do not have to be assumed. On the two old $T$'s the old form is zero.

On the five-dimensional basis (2), the image spanned by the attainable commutators (1) is the following codimension-one subspace of the ten-dimensional space of alternating matrices, with entries numbered $1,\ldots,5$ in the displayed order:
$$
 b_{12}+b_{13}+b_{23}+b_{24}+b_{25}+b_{34}+b_{35}=0 .
 \tag{3}
$$
For a check, list the ten columns in the order $12,13,14,15,23,24,25,34,35,45$. Evaluating (1) on sign automorphisms negating only the square roots at the displayed pair of generators gives these nine independent rows.

| first generator | second generator | row |
|---|---|---|
| -1 | 2 | `0011000001` |
| -1 | 3 | `1000001000` |
| -1 | 11 | `0110000011` |
| -1 | 107 | `1111001011` |
| 2 | 11 | `0011011110` |
| 3 | 11 | `1000111000` |
| 3 | 17 | `1000010000` |
| 11 | 107 | `0111111000` |
| 17 | 107 | `1100010100` |

The indicated relation annihilates every row, including those from the remaining pairs of generators, by direct substitution into (1). The [companion check](verify_iterated.py) verifies the rank and relation on all twenty-one pairs symbolically. The prime $p_0$ is used only as an independent coordinate outside the six older generators.

Put $\eta=b_{12}+b_{13}+b_{23}$. Choose a new form on (2) with first-three bits $(0,1,1)$, with entry $45$ equal to one and entries $14,24$ both equal to $\eta$. Set the remaining entries zero. Its value under the left side of (3) is $\eta$, the same as the old form, so the required **difference** belongs to the attainable space. The new form kills $F_1+F_2$. On the quotient with basis $F_2,F_3,T_0,T_1$ its matrix is
$$
 \begin{pmatrix}
  0&1&\eta&0\\1&0&0&0\\ \eta&0&0&1\\0&0&1&0
 \end{pmatrix},
$$
of determinant one. Section 1 now gives a positive-density class of completely locally square primes with this new normalized pairing. After restoring the two new root classes, apply Corollary 1.3(i) and Section 2.

For the numerical illustration $p_0=827$, the signs of the three explicit radicals in the companion theorem are $(+,+,-)$. Relative to its reference prime 131 this changes just $b_{12}$, giving $(1,1,1)$. Since $\langle F_1+F_2,F_1\rangle=1$, the class does not come from a rational point even though it is in the ordinary Selmer group. Thus the slope-three covering itself has no rational point for $n_0=973379$. Its insolubility at this one slope makes no assertion about $X_{973379}$ on other slopes. The positive-density companion result is obtained on the very same slope and with the new prime a square at every old bad place.

These conclusions do not remove the prime multiplier for arbitrary $n$. They identify an actual transfer obstruction and give affirmative families of coefficients that can be verified by fourth descent even when ordinary two-descent on the certifying slope has unbounded excess dimension.

## 4. Arbitrarily strong ordinary congruence matching

At any one extension step in Sections 2 or 3 one may additionally demand $\ell\equiv1\bmod m$ for an arbitrary preassigned finite modulus $m$. In Section 1 form the compositum with $\mathbf Q(\zeta_m)$ before lifting the sign automorphisms. Any commutator of lifts acts trivially on this abelian extension. Its projection on the earlier governing compositum is still the prescribed central element by (1). The product of commutators is central in the enlarged Galois group as well, since its restrictions to both component extensions are central. Chebotarev gives a positive density of primes with that restriction. This assertion is for each fixed modulus separately.

In particular the everywhere locally soluble, nonrational slope-three fibre at $973379$ acquires rational points on a positive density of its single-prime twists in the class $1\bmod m$ for **every** preassigned $m$. One may take a sequence of multipliers converging to $1$ in all finite local square classes. Its existence does not give a point on that original fibre.
