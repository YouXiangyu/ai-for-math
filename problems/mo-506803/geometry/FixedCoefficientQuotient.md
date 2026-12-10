# Rational points on the coordinate-sign quotient at the prescribed coefficient

Fix a positive square-free $n$ coprime to $290$. Quotient the original K3 surface by the change of sign of its third coordinate. Its quotient is the smooth degree-two del Pezzo surface
$$
                S_n:\quad x^4+y^4+Z^2=2n^2D^4
                      \quad\subset\mathbf P(1,1,2,1).
$$

**Theorem.** The surface $S_n$ has a Zariski-dense set of rational points. For every finite set $S$ of places there is a smooth rational slope $k$ at which the original quartic fibre has a local point at every place of $S$ and the quotient conic has a global point. One obtains infinitely many such slopes.

The input for the choice of line is the independently reviewed first stage of [the universal four-place construction](../descent/UniversalFour.md), sections 1–4. We recall precisely which properties of that stage are needed.

## 1. The quotient conic

Write $k=a/b$ and form
$$
 U=a(a+b),\qquad V=b(a-b),\qquad H=a^2-2ab-b^2,\qquad
 G=3a^2+2ab+b^2,\qquad K=a^2-2ab+3b^2 .
$$
Here $UK-VG=H^2$. With $u=x+y$ and $v=x-y$ the original fibre has equations
$$
 H u^2=-G z^2+4nUD^2,\qquad H v^2=Kz^2-4nVD^2 .
$$
On forgetting the square root $z$, elimination of $Z=z^2$ gives
$$
               K u^2+G v^2=4nH D^2,\qquad
               Z=(4nUD^2-Hu^2)/G .                               \tag{1}
$$
Conversely (1) implies both original equations with $z^2$ replaced by $Z$ and hence defines a point of $S_n$ via $x=(u+v)/2,\ y=(u-v)/2$. For any smooth real soluble slope here $D\ne0$ at a projective solution, since $K$ and $G$ are positive definite. The conic in (1) has bad reduction only among the divisors of $2nHKG$ after integral primitive normalization.

## 2. A quartic norm equation on the first line

Start with the first norm point and then the first rational line as in [UniversalFour, sections 1–4](../descent/UniversalFour.md). Outside a finite set of parameters in the base, the line gives a degree-two map $\phi:\mathbf P^1\to\mathbf P^1_k$. The fixed binary quartic $H_1=H(\phi)$ is irreducible and has a geometric root over a real number field with a real embedding. The norm blocks ensure the $K,G$-collision conditions outside a fixed finite set of primes for all primitive parameters. The first stage also specifies compatible local parameter neighborhoods at every prescribed place, coefficient prime, bad integral-model prime and extra exceptional place introduced by choosing the line. In the construction one may choose the real $a,b$ sector $a>3b>0$.

For use here these neighborhoods can be taken to give both a soluble original fibre and a Gaussian norm value for $H_1$. At all the original finite places $p\mid n$ the reference direction uses a unit $H$ by the original progression, including at $3$ and $7$. At $2$, $128\mid b/a$ gives $H/a^2$ a square unit. At all other original odd nonsplit Gaussian places one may take the named reference with $H$ a unit; the split places present no norm restriction. At the real place $H>0$. For the extra primes of failure of the reference fibre, the local ends of the first line chosen in section 4 of the cited note have $H$ a unit. At a newly exceptional prime where the reference fibre is already soluble, use its neighborhood: if $p\equiv3\pmod4$ divides $H$ to odd order, and $p\nmid 2n$, the original fibre could not have been locally soluble there. Thus the reference $H$ has even valuation at such a place. Simultaneous scaling of the two base coordinates changes $H$ by a rational square, which preserves the condition.

This also checks local norm solubility outside the prescribed finite set. At each such place evaluate $H_1$ at the reference point of the line. A nonzero unit is a Gaussian norm at odd unramified places. Any remaining odd-valuation inert prime of the reference $H$ would have been a failure of the original fibre and would therefore already have received an alternate endpoint. We may always use a small nonempty open neighborhood in the affine chart of the parameter line. Changing parameter chart multiplies the quartic by a fourth power.

The smooth projective model of
$$
                              Y^2+V^2=H_1(t,1)
$$
is a Châtelet surface with irreducible quartic. Its root field has a real embedding and hence does not contain $i$, so the quartic stays irreducible over $\mathbf Q(i)$. By [Colliot-Thélène–Sansuc–Swinnerton-Dyer, Theorem 8.11](https://geodesic.mathdoc.fr/item/JRAM_1987__374_152896/), it satisfies the Hasse principle and weak approximation [as recalled by Colliot-Thélène](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/rnoti-p1058.pdf#page=7). Choose a rational affine norm point preserving the neighborhoods above. Infinitely many different slopes can be obtained, for instance by local variation at the real place in a neighborhood where $H_1>0$ and $\phi$ is nonconstant.

At each new prime outside the fixed set, the conic (1) has a local point. At $p\mid K$ one may take $D=1,\ u=0$ and solve $v^2=4nH/G$; its unit residue is square by $H=-4b^2,\ G=8V\bmod p$, the first norm construction and the fact that $-2$ is square there. The same argument at $p\mid G$ uses $u^2=4nH/K$ with $H=4a^2,\ K=-8U\bmod p$. At $p\mid H$ the coefficients $K=4b^2\bmod p$ and $G=4a^2\bmod p$ are both square units. Thus it suffices that $nH$ be a sum of two $p$-adic squares. At split primes that holds automatically. At inert primes $n$ is a unit and $H_1$ is a Gaussian norm, so the valuation is even and the condition again holds. All higher multiplicities are covered by this local norm criterion. Other odd primes give smooth conics over finite fields and Hensel lifting. The original local points at the fixed exceptional places project to the conic. Hasse–Minkowski now gives a rational point of (1). Each soluble conic has infinitely many rational points, and the infinitely many distinct such fibres prove density on $S_n$. $\square$

## At most three extra primes on the third coordinate

**Corollary.** Given any bound $M$ and a finite set $S$ of places, infinitely many distinct square-free $h>1$, each coprime to $290n$ with at most three prime divisors all exceeding $M$, satisfy
$$
                         x^4+y^4+h^2 z^4=2n^2D^4,\qquad D\ne0
$$
with integers $x,y,z,D$. One may require $h$ to be a square locally at $S$. This corollary concerns a change in the third coordinate coefficient and keeps $n$ fixed on the right.

**Proof.** Enlarge the prescribed set for the theorem to contain the divisors of $870n$ and all primes up to $\max(M,10)$. At two additional large primes coprime to $6\cdot17 n$ prescribe $k\equiv3$. The original fibre has smooth good reduction there, and $H$ is a unit. In the first norm construction these are admissible congruences because all the six original labels are nonzero. At that slope the square classes of $nU/H$ and $-nV/H$ are $6n$ and $-n$. They are independent over $\mathbf Q$ for every positive odd $n$: the first has odd valuation at two and the other two nontrivial products are negative. Choose the two additional primes giving the Legendre-bit pairs $(1,0)$ and $(0,1)$ of these classes by Chebotarev. These conditions survive all stages above.

On the resulting smooth rational conic (1) the intersections with $Z=0$ are represented on $D=1$ by
$$
                    u^2=4nU/H,\qquad v^2=-4nV/H .
$$
They are four distinct points forming one Galois orbit of size four by the two symbol tests. The conic is isomorphic to $\mathbf P^1_{\mathbf Q}$. A rational parametrization by quadratic binary forms for $u,v,D$ gives $Z$ as a homogeneous binary quartic, irreducible and separable up to rational scalar: its four geometric zeros have exactly the orbit just described. There is no common base point in the conic parametrization. A change of homogeneous representatives of $u,v,D$ only changes the square class of $Z$ by a square. One may choose the real interval of parameters so that $Z>0$; indeed the chosen original fibre is locally soluble at the real place and has real points with third coordinate nonzero.

The following details ensure that the bound of three counts all the extra primes. At the original prescribed and exceptional primes use the already imposed local points on the original fibre, with $Z$ a nonzero square after an arbitrarily small perturbation on that smooth fibre if necessary. At a new prime $p\mid K$ or $G$ outside that set, the original genus-one fibre is locally soluble by the first norm construction, hence again one can use $Z$ a nonzero square. At a new $p\mid H$, choose $D=1$ in (1) with $u,v$ integral. This is possible by the square-unit coefficients and the local Gaussian norm condition just verified. Even when $p$ splits and the form is hyperbolic, an integral representation of the integral right-hand side is obtained by taking its two linear factors to be $1$ and the right-hand side. Then $Z=(4nU-Hu^2)/G$ is a unit, since $p\nmid 2nUG$. At an otherwise good prime $p>10$ the reduction of (1) has $p+1$ points; at most four geometric points have $Z=0$, since its form is not a multiple of the defining conic. Thus a nonsingular point with $Z$ a unit lifts. This covers all further finite places that have to be added to the exceptional support of the *parametrized* binary quartic. The conic isomorphism with $\mathbf P^1$ over $\mathbf Q_p$ lets us express the local points as parameter neighborhoods with the desired square class, independently of any coordinate denominators.

Choose one finite set covering all such denominators, resultants, coefficient constants, and quartic bad primes. Outside it, any prime appearing oddly in the square-free part of $Z$ divides the primitive integral binary quartic in the chosen parameter. Apply the dimension-one binary sieve as in the [three-prime corollary](../construct/FiveSplitPrimes.md): the size exponent relative to the number of parameters is $2$, the mean root count is one and the Richert bound is $<4$. Infinitely many distinct square-free parts occur by the same Mordell–Weil height bound for each fixed genus-one double cover. The local conditions exclude the finite exceptional primes from $h$, and the real condition makes $h$ positive. Write $Z=hz^2$ and clear denominators with the weights of $S_n$; this gives the stated integral solution. The same root-field argument even makes every new prime divide a split degree-one place of the chosen biquadratic splitting field. $\square$

The remaining first-point problem on $X_n$ asks for an actual rational square $Z$. The conic and Châtelet arguments establish the quotient and bounded-prime assertions above without supplying this last square.


## The two pencils and the square class on the quotient

The two rational conic bundles on $S_n$ have complementary classes $f$ and $2(-K_{S_n})-f$. To verify completeness, pull back to $X_n$ by the finite quotient $\pi$ that changes $z$ to $-z$. Pullback identifies the rational geometric Picard space of $S_n$ with the invariants of this involution, by push-pull. On the four-dimensional Galois-invariant Picard space generated by the four distinguished conics, this change of sign permutes their classes in two transpositions, as follows by substituting into their four signed plane equations. Thus $\operatorname{Pic}(\overline S_n)^{G_{\mathbf Q}}$ has rank two. Write $H_S=-K_{S_n}$. Then $H_S^2=2$, $H_S\cdot f=2$, and $f^2=0$. In their rational span the only classes of square zero intersecting $H_S$ in two are $f$ and $2H_S-f$. The Geiser involution $Z\mapsto-Z$ realizes the second class, because a divisor and its conjugate under the double-plane map sum to the pullback of their plane image with its pushforward multiplicity. A fibre maps to a plane divisor of degree two. The two classes are distinct and each determines a complete pencil.

For explicit formulas normalize $D=1$. Write $k,l$ for the parameters of a point and its image under $Z\mapsto-Z$ in the conic pencil. The equation $Ku^2+Gv^2=4nH$ is quadratic in the original slope variable. Its two roots are $k,l$, as one also sees by reversing the sign choice when recovering $Z$. Comparing coefficients gives, where the displayed denominators are nonzero,
$$
 u^2=\frac{2n(2kl+k+l)}{kl-k-l-1},\qquad
 v^2=\frac{-2n(k+l-2)}{kl-k-l-1},\qquad
 Z=\frac{2n(l-k)}{kl-k-l-1}.
$$
In particular exchanging the two pencils alone can change only the sign of $Z$.

## Local quantifiers and equivariant descent

After choosing a single admissible slope in the proof, **any later prescribed finite set of primes can be excluded from the divisors of $h$** without changing that slope. The local calculations produce a nonzero $Z$ of even valuation at every prime. Odd unramified primes outside the exceptional set also have a unit value immediately by the same conic point count. These finitely many open conditions can therefore be added when choosing the binary sieve coset. Imposing instead that $h$ be a *local square* at an additional place is possible for this slope exactly when its original genus-one cover has a local point: sufficiency follows by moving off $Z=0$ on the smooth local fibre and prescribing the resulting square class. One may always specify an arbitrary finite set for the square condition **before** selecting the slope.

The twist by the additional coefficient $h$ preserves the Kummer triple. In fact
$$
 E^{(h)}:\ Y^2=X(X+hnUK)(X+hnVG),\qquad
 m=(-UV,nUH,-nVH)
$$
is obtained with $X=-4n^2UV D^2/z^2$. The other two factors are $nUH v^2/z^2$ and $-nVH u^2/z^2$. When the conic point has square class $Z=h z^2$, it gives a point on the original genus-one fibre $C$ over $L=\mathbf Q(\sqrt h)$. Write that point as $P$ and write $\sigma$ for the nontrivial field automorphism. Then $\sigma P=\iota P$ where $\iota$ changes the sign of the original third coordinate. Its Jacobian image $R$ is exactly $P-\sigma P$ as an element of $E(L)$: after choosing any geometric point over $z=0$ as origin, the covering morphism is multiplication by two and $\iota$ acts by inversion.

This gives the constructive descent criterion
$$
       C(\mathbf Q)\ne\varnothing
         \quad\Longleftrightarrow\quad
       R\in(1-\sigma)E(L).
$$
Indeed $P-T$ is rational whenever $T-\sigma T=R$, and a rational point on $C$ supplies such a $T$ by subtraction from $P$. The known $R$ belongs to $E(L)^-$. Its counterpart in $E^{(h)}(\mathbf Q)$ has Kummer class $m$, which remains nontrivial for nonsquare $n$ since a trivial class would give an original point with $z=0$. Thus taking a half inside $E(L)^-$ does not implement this criterion. The possible point $T$ may involve both eigenspaces in the integral Mordell–Weil lattice.

Finally $S_n$ itself has weak weak approximation and the Hilbert property over $\mathbf Q$. The density proved above supplies a rational point away from all the exceptional curves and the anticanonical ramification divisor. [Demeio, Streeter and Winter, Theorems 1.1 and 1.3](https://doi.org/10.1112/plms.12601) then apply. For any fixed finite list of dominant rational self-maps of $S_n$, there exist rational inputs for which no map in the list produces a lift to $X_n$. Indeed the pullback of the double cover along each map is geometrically integral: otherwise the map would factor rationally through $X_n$, impossible since a geometrically rational surface cannot dominate a K3 surface in characteristic zero. The Hilbert property avoids the union of those finitely many degree-two images on a common domain of definition. This last statement concerns the finite list, not the existence of a first lift elsewhere.
