# At most five new split primes for each prescribed coefficient

**Theorem.** Let $c$ be a positive square-free integer coprime to $290$, let $K/\mathbf Q$ be any quadratic extension, let $M$ be a bound and let $S$ be any finite set of primes. Infinitely many distinct square-free integers $h>1$ satisfy the following conditions.

1. $h$ has at most five prime divisors. Each exceeds $M$, splits in $K$, and is prime to $290c$.
2. $h$ is a square in $\mathbf Q_p$ for every $p\in S$.
3. The equation $A^4+B^4+C^4=2(ch)^2D^4$ has an integral solution with $D\ne0$.

The integers $n=ch$ may all be realized on the same slope of the conic pencil, with $c,K,M,S$ fixed. The bound five concerns the total number of new prime divisors. The proof uses weak approximation for a Châtelet surface, a rational curve on that surface, and a weighted sieve for its irreducible binary octic.

## 1. Fixing the quartic and its initial local data

Use [the chosen quadratic-field theorem](ChosenQuadraticField.md), or [its Eisenstein version](SplitPrimeMultipliers.md) for $K=\mathbf Q(\sqrt{-3})$. Enlarge the initial set to include the primes $\le\max(M,10)$, the divisors of $870c$ and the ramified primes of $K$. That construction fixes a positive rational $r$, a quartic $W_r(t)$ and the Châtelet surface
$$
                         N_{K/\mathbf Q}(z)=P(t),\qquad P(t)=cW_r(t).
$$
The quartic is separable and irreducible even over $K$. Its splitting field $L/\mathbf Q$ is biquadratic and is disjoint from $K$. For real $t$, $W_r(t)>0$. Every positive square-free part $n$ of $W_r(t)$ at rational $t$ gives a point of $X_n$ by the quartic identity of the preceding notes. On this Châtelet surface there are affine local points at all places, and on the initial finite set one may require $W_r(t)/c$ to be a nonzero local square.

Choose a finite set $S_1$ containing the initial primes as well as the denominators, leading-coefficient primes and discriminant primes of $W_r$, using any fixed rational coefficient representation. We can require even valuation of $W_r(t)/c$ at all of $S_1$. At the added primes inert in $K$ this is automatic for a local norm point, since the valuation of $P$ is even and $P/(W_r/c)=c^2$. At added split primes one may choose some $t$ with $v_p(W_r(t))$ even. For clarity, at every $p\ge5$ this quartic has a unit polynomial model after scaling by a square. If $r$ is integral, then the leading coefficient $qU^2$ is a unit unless $r+1=0$ or $q=r^2+r+1=0$ modulo $p$. In the first case its constant coefficient $q(r^4+1)^2$ is the unit $4$. In the second case its reduction has a nonzero quadratic term, as computed in [the chosen-field proof](ChosenQuadraticField.md). If $v_p(r)<0$, multiply by the square of the fifth power of the local denominator of $r$; the leading coefficient is then a unit, since $qU^2$ has degree ten and leading coefficient one in $r$. In all cases a nonzero polynomial of degree at most four cannot vanish at all residues modulo $p\ge5$. This proves the assertion.

By weak approximation on the Châtelet surface choose a rational point $(t_0,z_0)$ in those neighborhoods, with $P(t_0)\ne0$. The order of every prime dividing the reference square-free multiplier
$$
                    h_0=\operatorname{sf}(W_r(t_0))/c
$$
is one in $h_0$ and is odd in $P(t_0)$. All such primes lie outside $S_1$ and split in $K$. In particular $W_r$ has good square-free reduction with unit leading coefficient there, $t_0$ is integral, and $W_r$ has a simple root at its reduction. The square-class conditions ensure that $h_0$ is an integer. The Hermitian norm convention is $N(z)=z\bar z$, where the bar is the nontrivial automorphism of $K/\mathbf Q$.

At every $p\mid h_0$ use $K\otimes\mathbf Q_p\simeq\mathbf Q_p\times\mathbf Q_p$. After multiplying $z_0$ by a rational point of the norm-one torus we can take its first component to be a unit and its second to have positive valuation, simultaneously at this finite set. Indeed this torus is rational via the conic $N(z)=1$, hence satisfies weak approximation. Multiplication does not change $t_0$ or $h_0$.

## 2. A rational curve of degree two over the $t$-line

Expand $P(t_0+x)=w_0+w_1x+w_2x^2+w_3x^3+w_4x^4$. Write
$$
                     z(x)=z_0+z_1x+z_2x^2 .
$$
Choose $z_1\in K$ subject to $\operatorname{Tr}(z_1\bar z_0)=w_1$. Choose a particular $z_{20}\in K$ satisfying $\operatorname{Tr}(z_{20}\bar z_0)=w_2-N(z_1)$, and vary $z_2=z_{20}+vJ$ with rational $v$ and $J=\sqrt d\,z_0$ for $K=\mathbf Q(\sqrt d)$. These choices exist since each trace equation is a nonconstant rational linear equation in two coordinates. Then
$$
 N(z(x))-P(t_0+x)=x^3(C_3+C_4x),\quad
 C_3=\operatorname{Tr}(z_1\bar z_2)-w_3,\quad C_4=N(z_2)-w_4 .
$$
The coefficient $C_3$ is linear in $v$ with nonzero slope provided $\operatorname{Tr}(z_1\bar J)\ne0$, which excludes at most one choice on the affine line for $z_1$. The polynomial $C_4$ has degree two with leading coefficient $N(J)\ne0$. Hence
$$
                 x=-C_3/C_4,\qquad t=\phi(v)=t_0+x
$$
gives a nonconstant rational curve on the Châtelet surface, with $\phi(\infty)=t_0$.

The map $\phi:\mathbf P^1\to\mathbf P^1$ has degree exactly two. Cancellation of a factor could only give degree one. A degree-one map would give a rational section over $\mathbf Q(t)$ of $N(z)=P(t)$. At the valuation defined by the irreducible quartic $P$, this norm equation is impossible: $K$ is disjoint from its root field, the constant quadratic extension is unramified and inert there, and the right side has valuation one.

## 3. Ensuring that no reference prime is unavoidable

We choose $z_1$ so that for every $p\mid h_0$ some parameter $v_p$ gives a unit value of $W_r(\phi(v_p))$. Here $p>10$, and the reduction of $P$ is separable with $w_1$ a unit. In the split local coordinates modulo $p$ write $z_0=(l,0)$ with $l\ne0$. If the first component of $z_1$ is $l_1$ then its second component is
$$
                 d_1=w_1/l\ne0 .
$$
If the first component of $z_2$ is $l_2$, its second reduces to $d_2=(w_2-l_1d_1)/l$, independent of $l_2$. Thus the residual root is the fractional linear expression
$$
                     x=\frac{w_3-l_1d_2-d_1l_2}{d_2 l_2-w_4}.
$$
Its determinant as a function of $l_2$ is $d_1w_4-w_3d_2+l_1d_2^2$. As a polynomial in $l_1$ it has degree three with nonzero leading coefficient $(d_1/l)^2$. Choose $l_1$ off its roots. One may now choose a finite $l_2$ for which the denominator and $W_r(t_0+x)$ are nonzero, since this Möbius transformation takes every projective residue and at most four are zeros of $W_r$. There is room since $p>10$.

Choose $z_1$ in the rational affine line by weak approximation so as to realize these choices, and retain the nonzero-slope condition from section 2. At the local level, the second component solving the exact trace equation for $z_1$ is integral by invertibility of the first component of $z_0$. The identical argument for $z_2$ allows the selected first component $l_2$ with both components integral at $p$. The affine parameter $v_p\in\mathbf Q_p$ exists since $J$ spans the trace-zero line. The mod-$p$ test is open and therefore gives the required rational-parameter local neighborhood. This handles every prime of $h_0$; its size is unrestricted. Every other newly exceptional prime can use a neighborhood of $v=\infty$, where the original reference square class is preserved.

## 4. The irreducible binary octic

Write $\phi=(B_0:B_1)$ with relatively prime homogeneous binary quadratics. The form obtained from
$$
                B_1^4 W_r(B_0/B_1)
$$
by clearing a scalar denominator and removing its content is an integral homogeneous octic $F$. It is irreducible over $\mathbf Q$. To check this explicitly, take any root $\alpha$ of $W_r$ in its root field $L$, and put $x_*=\alpha-t_0\ne0$. Its two inverse images are given by the linear equations in $v$
$$
              z_0+z_1x_*+(z_{20}+vJ)x_*^2=0,
       \qquad \bar z_0+\bar z_1x_*+(\bar z_{20}+v\bar J)x_*^2=0 .
$$
They lie in $LK$ and are interchanged by $\operatorname{Gal}(LK/L)$. They are distinct: a double inverse image would mean ramification above $\alpha$, hence above all four conjugate roots. A separable degree-two map of projective lines has only two ramification points counted with multiplicity by Riemann–Hurwitz. The equations give genuine inverse images since $C_3,C_4$ have no common zero, and $\infty$ maps to $t_0$. The field of each inverse image contains $\alpha$ and hence $L$; it has degree two over $L$. Thus its degree is eight, proving the claim. In fact the splitting field of the octic is the triquadratic field $LK$.

## 5. Counting the new prime divisors

Fix any finite exceptional set containing $S_1$, divisors of $h_0$, all primes of the constants relating $F$ to $B_1^4W_r$, and the finitely many discriminant, denominator and model primes. At $p\mid h_0$ use the alternative neighborhood from section 3. At all other exceptional primes use the reference near $v=\infty$. This preserves the stipulated local square conditions and removes all exceptional primes from the future multiplier. These choices define an ordinary primitive binary-parameter congruence class by CRT. At other primes every divisor of the square-free multiplier divides $F$: the denominator $B_1^4$ has valuation a multiple of four.

Here one can apply the binary Richert estimate in [the marked sieve, sections 1 and 4](../density/MarkedSieve.md) in the distinct-prime version of [the four-place proof, section 5](../descent/FourPlaces.md). We give the parameters because here *all* roots of the octic are marked. In a fixed box of side scale $Y$ of primitive parameters, write $X=Y^2$. Then $0<|F|\ll X^4$, and irreducibility gives mean root count $k=1$ by the prime ideal theorem. The binary lattice level is $X/(\log X)^A$ for sufficiently large fixed $A$, applicable since the octic is fixed, has bounded degree and no rational projective zeros. Mark the origin in the small-prime sieve to enforce local primitivity and remove pairs with a larger common prime as in the cited estimates. No squarefree-values estimate is required. Each distinct prime suffices for the count, and its valuation times its logarithm in $\log|F|$ pays for at least one copy.

With the dimension-one linear sieve take $v=4,\ w=1/100,\ u=400/399$. The cited Richert integral with $\mu=4,k=1$, $f_1(4)=2e^\gamma\log(3)/4$ and upper sieve bound $2e^\gamma/s$ for $0<s\le3$ is at most
$$
                 \frac{400}{399}\left(4+\frac{\log4}{\log3}\right)
                  <\frac{400}{399}\left(4+\frac{13}{10}\right)
                  =\frac{2120}{399}<6 .
$$
All changes from the fixed residue class affect only constants. Therefore $\gg X/\log X$ retained primitive pairs have at most five *distinct* nonexceptional prime divisors in $F$. Discard the finite projective parameters at poles of $\phi$. Rational projective parameters are distinct up to sign of their primitive binary pairs, so infinitely many parameters survive.

For each, write $W_r(\phi(v))=ch D^2$ with square-free part $ch$ as in [the chosen-field construction](ChosenQuadraticField.md). Its norm equation forces $h$ to be a global norm and all its primes split in $K$, ramified primes having been excluded. The exceptional primes are absent, and the remaining prime divisors number at most five. The quartic identity produces the desired point. Finally, if only finitely many $h$ occurred, infinitely many parameters would lie on one fixed quadratic twist of $y^2=F(v,1)$. Its smooth projective normalization has genus three because $F$ is a separable octic. This contradicts Faltings' finiteness theorem. Infinitely many $h>1$ occur. $\square$

The parameters $r$, $P$, $\phi$, $F$ and the exceptional modulus may all depend on $c,K,M,S$. The number five does not. The construction supplies a solvable multiple of each prescribed coefficient while retaining at most five new primes; it does not assert $h=1$.


## A three-prime bound when the splitting field may follow the slope

**Corollary.** For every admissible $c$, bound $M$ and finite set $S$, infinitely many square-free $h>1$ coprime to $290c$ and locally square at $S$ give $X_{ch}(\mathbf Q)\ne\varnothing$, with at most **three** distinct prime divisors of $h$, all exceeding $M$. They may all be required to split completely in a single biquadratic field which is chosen in the proof and is fixed as $h$ varies.

**Proof.** As in Sections 1–2 of [the Eisenstein construction](SplitPrimeMultipliers.md), take a positive integer $r$ such that the required local square classes $W_r/c$ are attainable at the places of $S$, the divisors of $870c$, and all primes up to $\max(M,10)$. Include the two independent symbol tests there to ensure that $W_r$ is an irreducible quartic with biquadratic splitting field $L_r$. Its degree-four homogeneous form has unit content at every prime $p\ge5$, by section 1 above. If any further exceptional prime needs to be removed, choose a parameter where the reduction is nonzero, which is possible at every such $p$ since the degree is strictly less than $p$. Thus all fixed coefficient, discriminant and model primes outside the original primes can be kept out of the multiplier. Use CRT on the finite parameter conditions. At a prime outside the exceptional set, any prime appearing to odd order in $W_r(t)$ gives a root modulo $p$; the leading coefficient is a unit there and a nonintegral $t$ gives even valuation. Since $L_r$ is Galois of degree four and acts regularly on the roots, that prime splits completely in $L_r$.

Apply the same binary sieve directly to this one quartic, so now $\mu=2$ and the mean root count is again one. The same parameters give a Richert bound at most
$$
             \frac{400}{399}\left(2+\frac{\log4}{\log3}\right)
                  <\frac{1320}{399}<4 .
$$
Consequently $\gg Y^2/\log Y$ primitive parameter pairs of height $\ll Y$ have at most three new prime factors. Removing squares gives the asserted coefficient $ch$. For each fixed multiplier $h$, the admissible parameters lift to the smooth genus-one curve $ch\,y^2=W_r(t)$. If it has a rational point, choose a rational origin and use its Mordell–Weil group. For fixed $h$, the number of such parameters of height $\le Y$ is $O_h((1+\log Y)^{r_h/2})$, where $r_h$ is the rank. Indeed, the pullback of the degree-one divisor of the $t$-line is an ample divisor of degree two on that elliptic curve. Its logarithmic height grows as a positive quadratic form on the Mordell–Weil lattice plus a linear form and a bounded error. The canonical-height lattice bound gives the asserted count, also for rank zero. Without a rational point the count is zero. Thus finitely many fixed $h$ cannot account for the sieve lower bound. $\square$

There is a simultaneous parity consequence in any prescribed finite list of other quadratic fields. Include their discriminant primes in $S$ and require $h$ locally square at all of them. Hilbert reciprocity then gives an even number of prime divisors inert in each field. For a two-prime multiplier the two Frobenius sign vectors in the list are identical; for three primes the three sign vectors sum to zero over $\mathbf F_2$. This parity conclusion alone does not imply individual splitting in those other fields.
