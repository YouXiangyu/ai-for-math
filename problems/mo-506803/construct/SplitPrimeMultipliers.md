# Solvable multiples with no new inert primes

Write $E=\mathbf Q(\sqrt{-3})$. Call a positive integer *admissible* if it is square-free and coprime to $290$. The question in [MathOverflow 506803](https://mathoverflow.net/questions/506803) asks for a rational point on
$$
           X_n:\quad A^4+B^4+C^4=2n^2D^4
$$
for each admissible $n$.

**Theorem.** Let $c$ be any admissible integer, $M$ any bound, and $S_0$ any finite set of primes. There are infinitely many distinct square-free positive integers $h$ with all the following properties.

- Every prime factor of $h$ is greater than $M$ and congruent to $1$ modulo $3$.
- The integers $c$ and $h$ are coprime, $n=ch$ is admissible, and $h$ is a square in $\mathbf Q_p$ at every $p\in S_0$, every $p\le M$, and every prime dividing $870c$.
- $X_n$ has a rational point, hence an integral solution with $D\ne0$.

In fact, for each initial choice of $c,M,S_0$ there is a single fixed slope $k$ in the usual genus-one pencil such that all the asserted solutions may be chosen on that slope, as the coefficient $n$ varies. The theorem is unconditional. It makes no assertion that $h=1$ can be obtained. If $c$ itself has an inert prime factor, the resulting $n$ cannot be of the form $3u^2+v^2$ and, by taking them arbitrarily large, all lie in the remaining range of the original problem.

## 1. The polynomial identity and its local flexibility

Use the [two-parameter identity and local square-class theorem](LocalClasses.tex). To fix notation, set
$$
\begin{aligned}
 q&=r^2+r+1,& U&=q(r+1)^2,& V&=r^4+1,& L&=(r^2-1)q,\\
 J&=3r^4+8r^3+12r^2+8r+3,& E_0&=2r^4-r^3-r+2 .
\end{aligned}
$$
Define
$$
\begin{aligned}
 x&=Ut^2+(r+1)Vt-rV,\qquad y=rUt^2-(r+1)Vt-V,\\
 z&=(r+1)(Ut^2-2Lt+V),\\
 W(r,t)&=q(Ut^2-V)^2+Jt\big((r+1)^2E_0t-(r^2-1)(Ut^2+V)\big).
\end{aligned}
$$
Then $x^4+y^4+z^4=2W^2$. For $r>0$, $W(r,t)>0$ for every real $t$. Indeed $UV-L^2=r(r+1)^2(r^2+1)q>0$, so $z>0$ and $W$ never vanishes; at $t=0$ it is positive.

We need two more properties from the linked note.

1. Given any finite set of primes and prescribed local square classes for $W$, unit classes being required at $2,5,29$, there exist integer residues for $r,t$ at each prime which ensure the required local class. These are open local conditions on the pair. This is proved there by a character sum bound and a finite check of simple zeros. Thus we may impose the requisite congruences on $r$, retaining at each prime a suitable local $t_p$.
2. For $r\ne0$ the polynomial coordinates parametrize a conic on the del Pezzo surface $x^4+y^4+z^4=2W^2$, at the slope $k=q/r$. Its equations are
$$
 (k-1)u^2+k(k+1)v^2=(k^2-2k-1)z^2,\qquad
 2W=k(z^2-v^2)-\big((u^2+v^2)/2+z^2\big)
$$
with $u=x+y,\ v=x-y$. Put
$$
 H=k^2-2k-1,\quad G=3k^2+2k+1,\quad K=k^2-2k+3 .
$$
On the chart $z=1$, the four zeros of $W$ satisfy
$$
                     u^2=-G/H,\qquad v^2=K/H.                   \tag{1}
$$
For $r>0$, our $k\ge3$ makes $k(k^2-1)HGK\ne0$. The four choices for $(u,v)$ give distinct values of the conic parameter $t$: the inverse is $t=(v-\rho u)/(1-u)$ with $\rho=(r-1)/(r+1)$. The denominator is nonzero since $G+H=4k^2$. The forward formula and this inverse identify the residue field of each root of $W(r,t)$ with that of the corresponding point in (1). Alternatively this follows from the explicit birational parametrization of the smooth conic, which extends to an isomorphism of smooth projective curves; the quartic has leading coefficient $qU^2\ne0$.

Crucially the starting value
$$
                W(r,0)=(r^2+r+1)(r^4+1)^2
$$
is always a rational norm from $E$: its first factor is $N_{E/\mathbf Q}(r-\omega)$ for $\omega^2+\omega+1=0$.

## 2. Making the quartic irreducible while keeping the local conditions

Let $S$ include $S_0$, every prime at most $M$, and every prime dividing $870c$. Prescribe $W/c$ to be a local square at each $p\in S$, using property 1. At $2,5,29$ this is permitted because $c$ is a unit.

Use two new distinct auxiliary primes $p_1,p_2$ outside $S$. Choose $p_1\equiv1\pmod{12}$, $p_2\equiv7\pmod{12}$, and both $p_i\equiv3\pmod{17}$. Dirichlet's theorem supplies arbitrarily large choices. They both split in $E$. Since $3$ is a nonsquare modulo $17$, quadratic reciprocity gives
$$
 \left(\left(\frac{-17}{p_1}\right),\left(\frac{3}{p_1}\right)\right)=(-1,+1),
 \qquad
 \left(\left(\frac{-17}{p_2}\right),\left(\frac{3}{p_2}\right)\right)=(+1,-1).
$$
At these two primes impose $r\equiv1$. Take $r$ to be any positive integer satisfying these and all previous congruences by the Chinese remainder theorem, and keep it fixed. At $r=1$ one has $k=3,\ -G/H=-17,\ K/H=3$. Thus at $p_1,p_2$ the two rational radicands in (1) have independent nonsquare-bit columns, and are units. They remain independent even over $E$, since $p_1,p_2$ split there. The four sign choices in (1) therefore form a single orbit of size four, even over $E$. In particular $W_r(t)=W(r,t)$ is a separable irreducible quartic over $\mathbf Q$.

## 3. A Châtelet surface supplies the multiplier

Consider the smooth affine part of the Châtelet surface
$$
                      s^2+3v^2=c\,W_r(t).                        \tag{2}
$$
At $p\in S$, take a local $t_p$ just chosen: $W_r(t_p)/c$ is a nonzero square, so $cW_r(t_p)$ is a norm, in fact a square. Elsewhere, including the real place, use $t=0$. At every finite prime outside $S$, $c$ is a unit and the quadratic extension $E/\mathbf Q$ is split or unramified there; at $2$ this statement is unnecessary because $2\in S$. Such a unit is a local norm. At the real place $c>0$ is a norm. Since $W_r(0)$ is already a global norm, (2) has a local point in each case.

Now use [Colliot-Thélène, Sansuc and Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces*, part II, Theorem 8.11](https://geodesic.mathdoc.fr/item/JRAM_1987__374_152896/). The irreducible-quartic case asserts the Hasse principle and weak approximation for (a smooth projective model of) the surface $s^2-av^2=P(t)$. See also [Colliot-Thélène's explicit statement of this case](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/rnoti-p1058.pdf#page=7). All our local points are on the smooth affine open with nonzero right side. Weak approximation allows us to choose simultaneous open neighborhoods there, preserving $W_r(t)/c$ in the square class at every $p\in S$.

To force arbitrarily large multipliers without changing $r$, let $\ell$ be an arbitrarily large prime outside $S$ splitting completely in the compositum of $E$ with the splitting field of $W_r$. Such primes exist by Chebotarev. Avoid the finitely many primes dividing the leading coefficient or discriminant of $W_r$. The polynomial has a simple root modulo $\ell$ and hence one can choose $t_\ell$ so that $v_\ell(W_r(t_\ell))=1$. Since $E$ is split at $\ell$, the norm equation (2) is soluble at this $t_\ell$. Impose this open condition as well, and use weak approximation. This gives a rational affine point $(s,v,t)$ of (2) satisfying all the conditions. Any finite number of such new split primes can be forced simultaneously.

Write $W_r(t)=n d^2$ for the unique positive square-free integer $n$ in its rational square class and some nonzero $d\in\mathbf Q$. The polynomial identity gives a rational point on $X_n$, and clearing denominators gives the desired integer solution. The conditions at $S$ make $n$ and $c$ have equal valuations at each prime of $S$, so $c\mid n$ and $h=n/c$ is square-free and coprime to $c$. Moreover $h$ is a square locally everywhere in $S$. Equation (2) implies
$$
                     h=\frac{s^2+3v^2}{c^2d^2}
                       \in N_{E/\mathbf Q}(E^\times).
$$
In each inert prime a rational norm has even valuation. The square-free $h$ therefore has no inert prime factor. The ramified prime three was included in $S$, so $3\nmid h$ either. All its prime factors thus split in $E$ and are $1$ modulo $3$, and none are at most $M$. The chosen $\ell$ divides $h$. Taking unbounded $\ell$ proves infinitude. $\square$

## Examples and scope

The same polynomial identity gives the following explicit examples, in each case with $c$ inert and a split-prime multiplier or product of split primes. They are illustrations; the theorem above covers every admissible $c$.

| $c$ | $n$ | $(A,B,C,D)$ |
|---:|---:|---|
| 11 | 1083203 | $(579,619,1202,1)$ |
| 17 | 32662049 | $(3621,6131,4840,1)$ |
| 23 | 24587 | $(1147,1203,2354,13)$ |

There is no conflict with [the generic obstruction for $c(t^2+3)$](../geometry/ScaledEisenstein.md). There we asked for a rational-function solution at a generic norm parameter. Here weak approximation yields many specially chosen rational points on a Châtelet surface and hence particular norm multiples. Neither conclusion settles whether $X_c(\mathbf Q)\ne\varnothing$ at every prescribed $c$.
