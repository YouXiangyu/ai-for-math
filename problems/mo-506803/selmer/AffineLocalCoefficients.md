# Multiplying three locally soluble coefficients at one fixed slope

Fix a smooth rational slope $k=a/b$ in primitive integral coordinates. Write $C_n$ for its original genus-one covering at positive coefficient $n$. The local solubility of $C_n$ only depends on the rational square class of $n$. Keep the notation $U,V,H,K,G$ of the earlier notes.

**Theorem.** The set of square classes of positive odd rationals for which $C_n$ is everywhere locally soluble is either empty or an affine subspace of the $\mathbf F_2$-space of positive odd rational square classes. In particular if $n_1,n_2,n_3$ are positive odd coefficients giving locally soluble coverings on this **same** slope, so is the squarefree part of $n_1 n_2 n_3$. The coefficients need not be coprime to one another. One can use actual known rational points on the three fibres as sufficient inputs. No rational point on the resulting fourth fibre is claimed.

## 1. Local quartic values

For a completion $F$ forget $D$ in
$$
 H u^2=-Gz^2+4nU D^2,\qquad H v^2=Kz^2-4nV D^2 .
$$
The quotient is the fixed smooth conic $Q:Vu^2+Uv^2=Hz^2$. If $Q(F)$ is empty there is no allowable coefficient. Otherwise identify it over $F$ with a projective line and parametrize $u,v,z$ by binary quadratic forms. The removed coordinate satisfies
$$
                     nD^2=(H u^2+Gz^2)/(4U).
$$
The right side becomes a binary quartic $f$, up to coordinate and rational-square changes. Its four distinct geometric branch points have $z\ne0$ and independently prescribed signs of the two square roots of $-G/H,K/H$. Their common field is
$$
                 L=F(\sqrt{-G/H},\sqrt{K/H})
                  =F(\sqrt{-GK},\sqrt{HK}).
$$
The Galois action is by translations on the two sign bits. In particular every branch point has field of definition $L$. If $L=F$, a rational branch point supplies a point with $D=0$ on every local twist.

Suppose $L\ne F$. There is no branch point at the rational parameter infinity. For every quadratic intermediate field $F'\subset L$, the four branch points can be divided into the roots of a monic quadratic $h$ over $F'$ and its conjugate. For $[L:F]=4$ use the two orbits of $\operatorname{Gal}(L/F')$. For $[L:F]=2$, pair one member of each two-element orbit into the first polynomial. Thus $f=c\,N_{F'/F}(h)$ after homogenization, for a constant $c\in F^\times$. All represented square classes are in a coset of the corresponding local norm subgroup.

At an odd finite prime the local square-class group has dimension two, and the norm subgroup of a nontrivial quadratic extension has index two. Thus the local image is contained in a set of at most two square classes. Any nonempty subset of such a set is affine over $\mathbf F_2$. This proves the assertion locally at every odd prime, including the ramified primes of any particular coefficient. At the real place fixing positive coefficients fixes their local square class outright.

## 2. Why the dyadic place also works for odd coefficients

If $a$ is odd and $b$ even, then $H,K,G\equiv1,1,3\bmod8$ since $a-b$ is odd and $2b^2=0\bmod8$. The normalized target is $(5,1)$ in dyadic square classes. The first shift $A=nUK$ is odd and the second $B=nVG$ is even. The point with $X=5/4$ realizes the target for every odd unit $n$. If $a$ is even and $b$ odd, then $H,K,G\equiv7,3,1\bmod8$. The target is $(5,5)$, the first shift is even and the second odd, and again $X=5/4$ works.

It remains to take $a,b$ odd. Put $m=(a-b)/2$. The odd units $H/2,K/2,G/2$ reduce to $7,1,3\bmod8$ for $m$ even, and to $1,3,1\bmod8$ for $m$ odd. Thus the two independent branch classes $-GK,HK$ are $(5,7)$ or $(5,3)$, respectively, after removing their squares. In either case $L/\mathbf Q_2$ is biquadratic. The two distinct quadratic subextensions give two independent local norm characters by nondegeneracy of the Hilbert pairing. The intersection of the two norm cosets has size at most two in the eight-element dyadic square-class group. Its nonempty subsets, including the subset of represented odd classes, are therefore affine. Taking the intersection of all the local conditions on rational square classes now proves the theorem: after translating by any one global locally soluble class, every nonempty local condition becomes a vector subspace.

## 3. A complete all-coefficients test on slope three

For a positive odd squarefree $n$ the fixed fibre
$$
          z^2=u^2+6v^2,\qquad n d^2=3u^2+17v^2
$$
(where $d=2D$) is everywhere locally soluble exactly under the following three elementary requirements.
$$
 n\equiv3\bmod4,\qquad 17\nmid n,\qquad
 (3/p)=(-17/p)=+1\quad\hbox{for every }p\mid n,\ p\ne3.
 \tag{1}
$$
Thus the allowed set has arbitrary numbers of coefficient prime factors. It involves no pairwise Legendre symbols. It tests only this fibre and gives no global point by itself.

At a prime outside $2,3,17$ the base cubic has good reduction. If $p\nmid n$, the normalized target $(-51,3)$ is a pair of units and passes. If $p\mid n$ the root images have independent valuation vectors; a unit pair passes exactly if both entries are square. This is precisely the last condition of (1).

At $2$, primitivity and $z^2=u^2+6v^2$ imply $v$ even and $u,z,d$ odd: an odd $v$ is impossible modulo eight, and if $u,v$ are even the other coordinates are also even. Thus $n\equiv3$ or $7\bmod8$. Conversely use $u=1$ and $v=0$ or $2$, respectively; the two required unit square roots exist.

At $3\nmid n$ one must have $(n/3)=-1$. Otherwise $v,d$ first vanish modulo three, and the second equation then forces $u$ divisible by three as well. For the good class take $u=v=1$. At $n=3n_0$ one must have $(n_0/3)=1$: write $v=3w$ and $n_0d^2=u^2+51w^2$. If $u,d$ were both divisible by three and $w$ a unit, the two sides have incompatible valuations; if $w$ is also divisible by three all coordinates would not be primitive. For the good class one can take $v=0$.

At $17\nmid n$ the unit $n$ must have $(n/17)=(3/17)=-1$ by the second equation. If $u,d$ both vanished modulo 17, $v$ would have to vanish too by valuations. The good class works by taking $v=0$. If $17\mid n$ then $u=0\bmod17$ and the first equation forces $v,z=0\bmod17$ since $(6/17)=-1$. The second would also force $17\mid d$ by squarefreeness of $n$. Hence this case is excluded.

Finally primes $p\ne3,17$ allowed by (1) are $1$ or $11\bmod12$. Since $17\equiv1\bmod4$ and $(-17/p)=1$, their character at 17 equals their sign $(-1/p)$. Their character modulo three is the same. For the factor $3$ itself one has $(3/17)=-1$. Thus, on the permitted prime support, the stated $3$- and $17$-conditions both say exactly $n\equiv3\bmod4$. The real conic intersection has a point for every positive $n$. This proves (1).

## 4. A related four-twist identity for the Cassels pairing

For a split rational elliptic curve $E$, fix a set $S$ as in [Smith's Theorem 3.2](https://arxiv.org/pdf/1607.07860#page=13). Suppose $d_0,d_1,d_2,d_3$ have the same local square classes at $S$, their product is a rational square, and two fixed global classes $F,G$ belong to the two-Selmer group on **all four twists**. Then
$$
            \sum_{j=0}^3\langle F,G\rangle_{E^{(d_j)}}=0.
 \tag{2}
$$
Indeed use a single governing field for this pair. At an outside prime where any $d_j/d_0$ has odd valuation, one twist has ramified and another unramified reduction in the twisting parameter. A class lying in both local images is locally trivial: the unramified good-reduction condition consists of unit pairs, and the ramified twist's root images have independent valuation vectors. Thus that prime splits in the minimal trivializing field of $F,G$. Choose the **same** degree-one prime ideal over it for all differences. The Artin variation in Smith's theorem can be computed by these ideals, one per differing valuation, because their product norms are the required rational ideals up to squares. Each such varying rational prime occurs an even number of times in the sum of the four variation bits. This proves (2), including the case of constant pairings.

For example write the four coefficients as $N,Nu,Nv,Nuv$. If $u,v$ are locally square on the old support and their prime divisors split the fields of $\alpha$ and the old classes being tested, then those **fixed** classes are admissible in all four groups. Rationality of $\alpha$ on the latter three fibres forces its old pairing with each such class to vanish. This may be used together with a separate radical-dimension bound. The identity does not require finding these three larger points by the same method, but it does require that the fibres be on one common rational slope. The product-progression argument gives the various smaller products on slopes chosen separately. It does not supply three points on a common slope for an arbitrary prescribed $N$. The local theorem in Sections 1–2 lacks this fourth-descent common-class restriction but concludes only local solubility.

## 5. Three actual rational points whose coefficient product has no point on the same fibre

On slope $3$ the following three distinct coefficients have explicit integer points (also satisfying the two equations of the slope-three covering):
$$
 \begin{array}{c|rrrr}
 n&A&B&C&D\\\hline
 12653927&1341&2209&4138&1\\
 143&3&7&14&1\\
 11&19&27&50&13
 \end{array}
$$
They arise from the binary conic parametrization at $(21,31),(1,1),(1,2)$ respectively. One has
$$
              12653927\cdot143\cdot11=973379\cdot143^2 .
$$
Thus the local-affine theorem certifies every place for $973379$ from three true points on an identical rational slope. Yet the normalized target on that very slope has a nonzero Cassels pairing by [the explicit $827$ example](IteratedFourthDescent.md). It has no rational point. All three input points, the product square, and the nonzero fourth-order signs can be checked using [verify_affine_local.py](verify_affine_local.py). This refutes a putative **global** three-product law on a single fibre; it does not refute the original surface conjecture.
