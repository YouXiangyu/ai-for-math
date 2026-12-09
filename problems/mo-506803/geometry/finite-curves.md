# A zero-density obstruction for fixed curves and algebraic slope rules

Consider the surface and its branch curve
$$
 Y:\quad A^4+B^4+C^4=2W^2\quad\subset\mathbf P(1,1,1,2),
 \qquad B_0=Y\cap\{W=0\}.
$$
The projection to $[A:B:C]$ is a double cover of $\mathbf P^2$. On $B_0$ it identifies the branch locus with the smooth, geometrically irreducible plane Fermat quartic. In particular, $B_0(\mathbf R)=\varnothing$.

For a square-free positive integer $n$, a solution means integers $A,B,C,D$ satisfying
$$
 A^4+B^4+C^4=2n^2D^4,\qquad D\ne0.
$$
It gives a point $P=[A:B:C:nD^2]\in Y(\mathbf Q)$. Dividing the four integers by their common gcd does not change $P$.

## Theorem

Fix a proper Zariski-closed subset $Z\subsetneq Y$ over $\mathbf Q$. Let $\mathcal N_Z$ consist of square-free positive $n$ admitting a solution with $P\in Z$. There is a set $\mathcal P$ of primes of positive natural density among the primes, all greater than $1000$ and congruent to $2$ modulo $3$, such that
$$
        n\in\mathcal N_Z \quad\Longrightarrow\quad
        p\nmid n\ \text{ for every }p\in\mathcal P .
$$
In particular $\mathcal N_Z$ has natural density zero among the positive integers. The same conclusions hold for any fixed finite list of curves, regardless of genus or the method used to find points on their twists.

The primes in $\mathcal P$ themselves are square-free, coprime to $290$, and outside the family $3a^2+b^2$. Thus the fixed construction misses a positive proportion of primes in the remaining range of [MathOverflow 506803](https://mathoverflow.net/questions/506803). The theorem does not say these primes lack solutions elsewhere on $Y$.

## Proof

**Specialization at a divisor of the twist.** Take primitive integral coordinates for a solution. If $p\mid n$ is odd, then $A,B,C$ cannot all be divisible by $p$. Otherwise $D$ would be a unit and the valuations of the two sides would be at least $4$ and exactly $2$, respectively. Consequently $[A:B:C:nD^2]$ reduces to a well-defined point of $B_0(\mathbf F_p)$. In particular one can use an ordinary affine chart obtained by normalizing one of $A,B,C$ to $1$ and dividing $W$ by the square of that unit.

Remove from $Z$ any irreducible components contained in $B_0$, retaining the union $Z'$ of the other components. This loses no points in question since $nD^2\ne0$. The intersection $Z'\cap B_0$ has dimension at most zero, because $Y$ is a surface and $B_0$ is geometrically irreducible. Its reduced geometric support $T$ is finite and complex conjugation has no fixed point on $T$.

**Good reduction of the finite intersection.** Take projective closures of the equations over $\mathbf Z[1/2]$ after clearing denominators, and intersect them there. After discarding finitely many primes the reduced support of this intersection is finite étale over the base and has geometric generic fibre $T$. Here are details of this step. Take the reduction of the total intersection scheme, which has the same points over fields. Remove vertical components by inverting finitely many primes. The locus in the base where a fibre is positive dimensional is closed by properness and excludes the generic point. Away from this finite locus the scheme is proper and quasi-finite, hence finite. Its generic algebra is a finite product of separable number fields. Inverting the finitely many additional primes needed for freeness and a unit discriminant makes the algebra finite étale. If $T$ is empty, properness already shows that all remaining fibres are empty. This argument also handles tangencies in the original intersection.

Choose a finite Galois extension $L/\mathbf Q$ splitting $T$ and containing $\mathbf Q(\zeta_3)$. For a good unramified prime $p$ the geometric special fibre of the finite étale scheme is identified with $T$ with its Frobenius action, up to conjugacy. Thus it has an $\mathbf F_p$-point exactly when Frobenius fixes a point. Exclude also the primes at most $1000$. Let $\mathcal P$ consist of the remaining primes whose Frobenius conjugacy class is that of complex conjugation $c$ in $G=\mathrm{Gal}(L/\mathbf Q)$. By the [Chebotarev density theorem, for example Lenstra, Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3), this set has prime density $|\mathrm{Cl}_G(c)|/|G|>0$. Its primes satisfy $p\equiv2\pmod3$ by restriction to $\mathbf Q(\zeta_3)$. No conjugate of $c$ fixes a point of $T$. The specialization above now gives a contradiction whenever $p\in\mathcal P$ divides $n\in\mathcal N_Z$.

For such a prime $p$, divisibility $p\mid 3a^2+b^2$ would force $p\mid a,b$. Indeed $-3$ is a nonsquare since a square root would give a nontrivial cube root of unity modulo $p$. This proves the assertion about the remaining range.

**From forbidden primes to integer density.** For any finite subset $E\subset\mathcal P$, the Chinese remainder theorem gives the exact density $\prod_{p\in E}(1-1/p)$ of integers avoiding all its primes. This bounds the upper density of $\mathcal N_Z$. Positive prime density and the prime number theorem imply $\pi_{\mathcal P}(x)\gg x/\log x$ for all sufficiently large $x$. Partial summation gives
$$
 \sum_{\substack{p\le x\\p\in\mathcal P}}\frac1p
 =\frac{\pi_{\mathcal P}(x)}x+
 \int_2^x\frac{\pi_{\mathcal P}(u)}{u^2}\,du\ \longrightarrow\ \infty.
$$
Since $\log(1-1/p)\le-1/p$, the upper density bound tends to zero. The conclusion also holds as a relative density in the square-free integers coprime to $290$, which have positive density. $\square$

## A stronger obstruction for algebraic slope rules

The same argument allows a slope to depend algebraically on $n$. Use
$$
 T_0=A^2+B^2+C^2,\qquad
 [s:t]=[T_0+2W:C^2-(A-B)^2]\in\mathbf P^1(\mathbf Q).
$$
The first entry is positive on points obtained from solutions. This is the slope $k=s/t$ of the conic construction, including its value at infinity.

**Corollary.** Fix a nonzero polynomial $F(N,s,t)\in\mathbf Q[N,s,t]$ homogeneous in $s,t$. Restrict to solutions satisfying $F(n,s,t)=0$. The same forbidden-prime and density-zero conclusions hold, also for any finite list of such rules.

**Proof.** Clear denominators and divide by the largest common power of $N$, which changes no condition at positive $n$. Now $F(0,s,t)$ is a nonzero homogeneous polynomial. When $p\mid n$, reduce the slope in primitive projective coordinates, so at least one of $s,t$ is a unit. Even if the displayed ratio defining it becomes indeterminate after reduction, cross multiplication gives
$$
 F(0,s,t)=0,\qquad tT_0=s\big(C^2-(A-B)^2\big),\qquad [A:B:C]\in B_0 .
$$
Over $\overline{\mathbf Q}$ the first equation gives only finitely many slopes. For each, the second gives a nonzero quadratic form in $A,B,C$, since $T_0$ and $C^2-(A-B)^2$ are linearly independent. A nonzero quadratic form cannot contain the irreducible plane quartic $B_0$. Hence these equations define a finite geometric support in $B_0\times\mathbf P^1$ without real points. Apply the proof above to this projective intersection. For finitely many rules take their product. $\square$

This includes fixed slopes, rational-function slopes in $n$, and any fixed finite cover of the $n$-line equipped with a rational slope function. In the last case the image in the product of the $n$-line and the slope line satisfies an algebraic relation by elimination. The statement concerns rational slopes of actual solutions. It imposes no uniform restriction on a search which chooses unrelated slopes for different $n$.

## An explicit example

Consider the conic construction
$$
 C^2=(A+B)^2+6(A-B)^2,\qquad 4W=3(A+B)^2+17(A-B)^2.
$$
Every prime $p\equiv-1\pmod{51}$ is forbidden for this construction. In fact $p$ is odd and quadratic reciprocity gives
$$
 \left(\frac{-51}{p}\right)=
 \left(\frac p3\right)\left(\frac p{17}\right)=-1 .
$$
If $p\mid n$, reduction of the second equation forces both $A+B$ and $A-B$ to vanish, and the first then gives $C=0$ modulo $p$, contradicting primitivity as above.

The square-free number $23437=23\cdot1019$ illustrates the distinction between a restriction on a construction and an obstruction to the original equation. The prime $1019$ is $-1$ modulo $51$, yet
$$
 7^4+307^4+532^4=88\,985\,460\,978=2\cdot23437^2\cdot3^4.
$$
This is a solution outside that conic. The coefficient is coprime to $290$, exceeds $1000$ and cannot equal $3a^2+b^2$ since $1019\equiv2\pmod3$ divides it exactly once.

## Why two independent parameters matter

A fixed rational map from a curve to $Y$ has image in a proper closed subset after taking its closure. A finite collection of such maps is covered by the theorem. A map from a two-dimensional parameter space can instead be dominant.

For instance, in the [two-parameter construction](../construct/LocalClasses.tex), put $q=r^2+r+1$, $U=q(r+1)^2$, $V=r^4+1$ and $L=(r^2-1)q$. Its projection to the plane on the chart $C\ne0$ has coordinates
$$
 \frac AC=\frac{Ut^2+(r+1)Vt-rV}{(r+1)(Ut^2-2Lt+V)},\qquad
 \frac{A+B}{C}=\frac{Ut^2-V}{Ut^2-2Lt+V}.
$$
At $t=0$ these are $-r/(r+1)$ and $-1$. The derivative of the second with respect to $t$ there is $-2L/V$. The Jacobian determinant with respect to $(r,t)$ at $(2,0)$ is therefore $14/51\ne0$. The plane projection is dominant, and hence so is the map to $Y$ since $Y\to\mathbf P^2$ is finite. The fixed-curve theorem places no density bound on this entire family. Dominance alone gives no guarantee that a prescribed square class of $W$ occurs at a rational parameter pair.


## Uniformly bounded projective degree, even with coefficients chosen separately

**Corollary.** Fix a positive integer $b$. For each $n$, let $X_n\subset\mathbf P^3$ be the quartic of the original equation. Restrict to solutions whose projective points lie on a geometrically rational integral curve of hyperplane degree at most $b$ on $X_{n,\overline{\mathbf Q}}$. These $n$ again satisfy the forbidden-prime and density-zero conclusions. The curves may be selected separately for each $n$ without any algebraic dependence on $n$.

This includes nonconstant parametrizations by four homogeneous polynomials of the same degree at most $b$ in two variables after common factors are cancelled. A degree bound solely on the map to the slope line is a different condition and does not furnish the projective degree bound used here. Constant parametrizations are excluded.

**Proof.** Work over $\overline{\mathbf Q}$. The isomorphism
$$
 X_n\longrightarrow X_1,\qquad
 [A:B:C:D]\longmapsto[A:B:C:\sqrt n\,D]
$$
preserves hyperplane degree. The projection $X_1\to Y$ squares the last coordinate, so the composite sends every solution to the point $[A:B:C:nD^2]$ used above.

There are only finitely many geometrically rational integral curves of degree at most $b$ on $X_1$. To see this, for each $1\le d\le b$ take the parameter space of four homogeneous binary forms of degree $d$ up to common scaling, with no common zero and satisfying the quartic equation identically. These are locally closed conditions in a projective space, so the parameter space has finitely many irreducible components. It contains the normalization map of every rational curve of degree $d$, since pullback of the hyperplane bundle to the normalization $\mathbf P^1$ has degree $d$.

If infinitely many distinct image curves occurred, the evaluation morphism from some irreducible component times $\mathbf P^1$ would have dense image in $X_1$. Indeed, a proper closed subset of a surface contains only finitely many integral curves. Take the reduced component and restrict to its smooth locus $H$. In characteristic zero the dominant evaluation map $e:H\times\mathbf P^1\to X_1$ has differential of rank two at a general point, and the differential in the $\mathbf P^1$ direction is nonzero there since the maps have positive degree and are separable. Select a tangent direction in $H$ whose image is independent of that vertical image. A smooth locally closed curve $J\subset H$ through the parameter point with this tangent direction is obtained by cutting in local étale coordinates by a line and shrinking around the point. Thus the restriction of $e$ to $J\times\mathbf P^1$ still has differential of rank two at that point.

Adjunction gives a nowhere vanishing regular two-form on the smooth quartic $X_1$. Its pullback to $J\times\mathbf P^1$ is nonzero at the chosen point. But the canonical bundle of this product restricts to $\mathcal O_{\mathbf P^1}(-2)$ on every fibre over $J$, so any regular two-form vanishes on every fibre as a section of the restricted canonical bundle. This contradiction proves the finiteness assertion.

Project the resulting finite list of curves on $X_1$ to $Y$. Their union, or equivalently the union with all their Galois conjugates, lies in a proper closed subset defined over $\mathbf Q$. The theorem applies. $\square$
