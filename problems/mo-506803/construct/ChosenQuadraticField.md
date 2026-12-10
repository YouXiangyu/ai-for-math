# Multipliers split in any one prescribed quadratic field

Let $X_n$ and admissibility have the meanings in [the Eisenstein case](SplitPrimeMultipliers.md). Here the splitting field can be freely specified, even when it is unrelated to $X_n$.

**Theorem.** For each admissible $c$, each quadratic number field $K$ and each finite set of primes $S_0$ and bound $M$, there are infinitely many square-free $h>1$ for which $X_{ch}$ has a rational point, $ch$ is admissible, and all the following hold:
$$
 \gcd(h,c)=1,\qquad p\mid h\Longrightarrow p>M
                   \ \hbox{ and }\ p\hbox{ splits in }K.
$$
One can require $h$ to be a square locally at every place of $S_0$, every prime $p\le M$, and every prime dividing $870c$ or ramifying in $K$. A single slope in the conic pencil suffices for the infinitely many points on the varying twists. The theorem is unconditional; it specifies one quadratic field at a time.

For $K=K_0=\mathbf Q(\sqrt{-3})$ the preceding note applies directly. Assume $K\ne K_0$ and let $K=\mathbf Q(\sqrt d)$. Use all the polynomials, the two-parameter identity and the local square-class flexibility in Sections 1–2 of [that note](SplitPrimeMultipliers.md). We still have
$$
                W(r,0)=q(r)(r^4+1)^2,\qquad q(r)=r^2+r+1 .
$$
This time $q(r)$ need not be a global $K$-norm, even though it is a $K_0$-norm. The following construction controls it at all places outside a fixed finite set.

## Choosing the local signs

Let $S$ include the real place, all the primes just specified and all places ramifying in $K$. At each finite $v\in S$ take $r_v,t_v$ from the local square-class construction so that $W(r_v,t_v)/c$ is a nonzero square in $\mathbf Q_v$. These choices may be perturbed to have $q(r_v)\ne0$, since the square condition is open and $q$ has only finitely many roots. At the real place choose any $r_v>0,t_v$; the same ratio is positive. For each such place set
$$
                         \epsilon_v=(d,q(r_v))_v
$$
in multiplicative Hilbert-symbol notation.

If their product is $-1$, add an arbitrarily large prime $p_0$ outside $S$, split in $K_0$ and inert in $K$. This is possible by Chebotarev since the two quadratic fields are distinct. The polynomial $q$ then has a simple root modulo $p_0$. Choose $r_{p_0}$ reducing to that root such that $v_{p_0}(q(r_{p_0}))=1$. It gives Hilbert symbol $-1$ because $K_{p_0}/\mathbf Q_{p_0}$ is unramified quadratic. At this extra prime only local norm solubility is needed, not the square condition. In the residue field, $r^3=1$ and $r\ne1$. Hence $U=L=0$, $V=r+1\ne0$, $J=-(r+1)$, and $E_0=r+1$ in the notation of the polynomial identity. In particular $W(r,t)$ reduces to a nonzero quadratic polynomial in $t$ with leading coefficient $-(r+1)^4$. Choose $t_{p_0}$ away from its roots, so that $c W(r_{p_0},t_{p_0})$ is a unit and therefore a local norm. These conditions are open. Write $S'$ for $S$ together with $p_0$ if it was needed. The augmented product of the signs is now $+1$.

There exists $b\in\mathbf Q^\times$ whose Hilbert signs $(d,b)_v$ are precisely the signs just chosen on $S'$ and $+1$ elsewhere. Here is the global step. Prescribe a local Brauer invariant $1/2$ at the negative signs and zero elsewhere. Their sum is zero, so Brauer–Hasse–Noether gives a global Brauer class. At a place with nonzero invariant $K_v$ is a field of degree two, hence restriction to $K$ kills that invariant. The restriction therefore vanishes globally by the same theorem over $K$. By the cyclic description of the relative Brauer group $\ker(\operatorname{Br}\mathbf Q\to\operatorname{Br}K)\simeq\mathbf Q^\times/N_{K/\mathbf Q}(K^\times)$, the class is the quaternion $(d,b)$ for some such rational $b$.

## A rational quadric fixes $r$

Consider the smooth quadric given on an affine chart by
$$
                       s^2-dv^2=b\,q(r).
$$
Its projective quadratic form is nondegenerate, since $r^2+ru+u^2$ has nonzero discriminant. It has a local affine point with the specified $r_v$ for $v\in S'$ by equality of the two Hilbert signs. At all other places take $r=0$, since $(d,b)_v=+1$. The Hasse–Minkowski theorem gives a rational point on the projective quadric. A smooth projective quadric of dimension two with a rational point is rational and satisfies weak approximation, so a rational affine point can approximate all the specified local points.

We may also make $W_r$ irreducible even over the selected field $K$. At $r=1$ the branch radicands $-G/H,K'/H$ of [the preceding note](SplitPrimeMultipliers.md) are $-17,3$. Here $K'$ denotes the polynomial $k^2-2k+3$. At $r=2$, one has $k=7/2$ and $(H,G,K')=(17,179,33)/4$, giving square classes $-17\cdot179,17\cdot3\cdot11$. The two pairs span disjoint two-dimensional subspaces of $\mathbf Q^\times/\mathbf Q^{\times2}$: each nonzero class of the second pair's span contains $11$ or $179$, while none of the first pair's classes does. The two resulting biquadratic fields intersect trivially. Choose $r_*\in\{1,2\}$ for which the corresponding biquadratic field is disjoint from $K$.

By Chebotarev choose two primes outside $S'$ and all the fixed denominators, discriminants and numerators involved, both split in $K$, whose two Legendre bits for the branch radicands at $r_*$ are $(1,0)$ and $(0,1)$. Disjointness guarantees that these Frobenius choices exist. At these two primes every nonzero value is a local norm, so the quadric has points with $r=r_*$. Include $r\equiv r_*$ there in weak approximation. These two tests guarantee that the branch radicands for the resulting $r$ are independent even in $K^\times/K^{\times2}$. Thus the four roots of $W_r$ form a single orbit over $K$ as well as over $\mathbf Q$. Choose the approximations fine enough to retain at all of $S'$ the desired open conditions on $W(r,t_v)$ and at infinity to have $r>0$. We now have a *fixed rational* $r$ for which $W_r(t)$ is a separable irreducible quartic and $bq(r)$ is a global norm. The polynomial identities used here hold over $\mathbf Q$ and do not require $r$ integral away from the specified places.

## Finishing on a single Châtelet surface

Take the surface
$$
                           s^2-dv^2=cW_r(t).
$$
At each $v\in S$ use the chosen local $t_v$: the right side is a nonzero square. At $p_0$, if present, it is a unit in an unramified extension. At all places outside $S'$ take $t=0$. Indeed $c$ is a local norm there since it is a unit and $K$ is split or unramified, $b$ is a local norm by construction, and $bq(r)$ is a global norm. Thus $cW_r(0)=c q(r)(r^4+1)^2$ is a local norm, even if $r$ is not integral there.

The Hasse principle and weak approximation for irreducible quartic Châtelet surfaces apply as in [Colliot-Thélène–Sansuc–Swinnerton-Dyer, Theorem 8.11](https://geodesic.mathdoc.fr/item/JRAM_1987__374_152896/), [also summarized by Colliot-Thélène](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/rnoti-p1058.pdf#page=7). Take a rational affine point keeping all specified square classes in $S$. To make the multiplier unbounded, additionally require an arbitrary new sufficiently large prime $\ell$ splitting completely in the compositum of $K$ and the splitting field of $W_r$ to divide $W_r(t)$ exactly once. Outside a fixed finite set the polynomial has a simple root there and the norm equation is soluble at any nearby value of $t$, so this is an allowed local open condition. There are infinitely many possible $\ell$ by Chebotarev.

Writing $W_r(t)=ch z^2$ with $ch$ its square-free part works exactly as before. Every $p\mid c$ has the same valuation parity in $W_r(t)$ and in $c$, so $c$ divides the square-free part just as asserted. Moreover $h=N_K(s+v\sqrt d)/(c z)^2$ is a global norm. Since $h$ is square-free, no inert prime of $K$ divides it; ramified primes have been excluded by the square conditions in $S$. All remaining prime factors split. The polynomial identity yields a rational point of $X_{ch}$. $\square$

There is a further necessary splitting property for these particular multipliers away from finitely many exceptions. The quartic $W_r$ has a biquadratic splitting field $L_r=\mathbf Q(\sqrt{-G/H},\sqrt{K'/H})$, where $K'$ is the quadratic polynomial called $K$ in the preceding note. The two radicands are independent by construction, and the four roots form a regular Galois orbit. If $p$ is away from the denominators, leading coefficient and discriminant of $W_r$, an odd valuation of $W_r(t)$ forces $t$ integral at $p$ and a root modulo $p$. (Nonintegral $t$ would give valuation $4v_p(t)$.) A degree-one prime for this Galois quartic splits completely, so $p$ splits in $L_r$ as well. The exceptional primes depend on $r$, which was chosen after the original local data.

The output is still a point for a multiple of the prescribed coefficient. In particular, requiring the multiplier's prime divisors to split in a chosen field cannot simply be replaced by requiring that the multiplier be one.
