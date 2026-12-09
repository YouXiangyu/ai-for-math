# A moving denominator with no prescribed cross-symbol

The following is a **conditional reduction**, not a proof of existence of the requested prime values. It removes the one-variable restriction in [SelmerDescent.md, §6](../conditional/SelmerDescent.md). The extra linear prime introduced by varying the denominator presents one uncontrolled Legendre symbol. A single additional fixed prime eliminates it, irrespective of its value.

## Statement

Fix squarefree $n>1$ coprime to 290. Adopt $S,b_0=2^7 3^j7^{[7\mid n]},e$, the residue conditions on $a$, the initial formal space $W_0$ and the $d=\dim W_0-3$ independent auxiliary tests from that note. Write $L_a,L_P,L_M$ for their three squarefree products, and $\mathcal L$ for their union of prime divisors. Let $m$ be divisible by $8,27$, every prime of $S$ and the square of every prime of $\mathcal L$. No other primes are needed. Choose a new prime $T\equiv1\bmod m$ outside the fixed support by Dirichlet. Require

* $a$ in its original terminal progression modulo $m$, and $a\equiv T\bmod T^2$,
* $q\equiv1\bmod m$ and $q$ in any fixed nonzero nonsquare class modulo $T$, and $b=b_0q$.

Write $P=a+b,\ M=a-b,\ U=aP,\ V=bM$, and

$$
 H=a^2-2ab-b^2,\qquad K=(a-b)^2+2b^2,\qquad
 g=\frac{3a^2+2ab+b^2}{3^e}.
$$

Suppose $a>3b>0$ and all seven numbers

$$
 \alpha=\frac a{TL_a},\qquad \pi=\frac P{L_P},\qquad
 \mu=\frac M{L_M},\qquad q,\qquad H,\qquad K,\qquad g \tag{1}
$$

are mutually distinct primes outside the fixed support $S\cup\mathcal L\cup\{T\}$. Then the fibre is everywhere locally soluble and its Jacobian has 2-Selmer dimension exactly three. With the low-corank BSD input in [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), the original quartic has a rational point, hence an integral solution with nonzero last coordinate.

The system (1) consists of **four pairwise independent linear forms and three irreducible binary quadratics** on a lattice coset. It has no fixed prime divisor. At the modulus primes this follows from the prescribed residues, including the nonzero linear quotient at each designated prime. Outside them one can vary the projective slope $a:b$ freely. At most ten slopes are forbidden for $p\ge11$, at most four for 5, and at most six for 7 since only $H$ has roots there among the quadratics. The discriminants before scaling are $8,-8,-8$ in the affine slope, proving irreducibility. Any sufficiently large prime tuple in a fixed closed subcone of $a>3b>0$ with both coordinates comparable is automatically made of distinct primes outside the fixed support. Indeed coincidences outside 2 and 3 force either a common divisor of $a,b$ or a root common to two distinct forms, and $q\mid a$ is excluded once $\alpha\ne q$. For avoidance of the possible linear equality $\alpha=q$ one may choose the subcone disjoint from that line. Equivalently $\gcd(a,b)=1$ already follows from primality of $K$.

## Local solubility and the sole unknown bit

At $S$ all the old data are unchanged because $q\equiv1\bmod m$. The old local-solubility proof applies at $a,P,M,H,K,g$. Its Jacobi computations still use the whole forms. The new contribution to $(b/K)$ is $(q/K)=(K/q)=1$. At $q$ use $v^2=z^2$ and $u^2+3z^2=4nD^2$ in the reduced equations with $z\ne0$, choosing $D,z$ on the conic. A smooth projective conic over $\mathbb F_q$ has more than two points, and at most two have $z=0$. Choosing $z\ne0$ gives the required independent gradients. The same local calculation at the new prime $T\mid a$ as at the old primes of $a$ applies.

Use additive notation $[u]_p=0,1$ for square and nonsquare residue of a unit. The only unknown bit needed below is

$$ \lambda=[a]_q. $$

Because $T$ and $q$ are 1 modulo 8 and square at every old fixed odd prime, all old fixed square classes are squares at $T,q$, including $-1$. By reciprocity $[T]_q=[q]_T=1$. Further,

$$
 [q]_H=[q]_K=[q]_g=0,\qquad
 [T]_H=[T]_K=[T]_g=0,\qquad
 [q]_\mu=\lambda,\quad [T]_\mu=1.                         \tag{2}
$$

Indeed $H,K,g$ at $q$ are $a^2,a^2,3^{1-e}a^2$ modulo $q$. At $T$ they are $-b^2,3b^2,b^2/3^e$. The last two equalities follow from $\mu=M/L_M$ and reduction at $q,T$.

## An exact cancellation

Use the local Kummer coordinates $(c,d')=(x,x+A)$, where $A=nUK,\ B=nVG$ and $A-B=nH^2$. The old local rules remain valid. At $T$ use the $A$-side rule and at $q$ the $B$-side rule. In particular every actual Selmer element has the form

$$
 c=C\alpha^x\pi^y K^z\mu^s g^t q^h T^r,\qquad
 d'=D\alpha^x\pi^y K^z H^w T^r,
$$

with $C,D$ supported on $S$, the sign and the old auxiliaries $\mathcal L$. At $T$ the condition that $(c/d')(-n)^r$ be a square reduces to $s+h=0$ by (2) and the evaluations there. At $q$ the condition that $d'n^h$ be a square reduces to

$$
       h=s,\qquad r=x+\lambda(x+y).                         \tag{3}
$$

Here $[\alpha]_q=\lambda+1$ and $[\pi]_q=\lambda$. The two equations (3) are a convenient way to eliminate both added variables.

For an aggregate vector $y_0$ of the formal space, written in the old notation with $C_0,D_0$ supported only on $S$ and the sign, define its image on the actual curve by

$$
\begin{aligned}
 c &= C_0 a^x P^y K^z M^s g^t q^s T^\eta,\\
 d'&= D_0 a^x P^y K^z H^w T^\eta,\qquad \eta=\lambda(x+y).
\end{aligned}                                                     \tag{4}
$$

The map is linear and injective, since the six remaining prime labels retain their exponents and the original support is disjoint from them. It passes at $T,q$ by (3).

At $S$ the additional factors are squares and the old local classes are unchanged. At $H,K,g$ the old symbol computations for the whole forms carry over: the evaluations of the quadratics at $a,P,M$ still involve $b^2$, and the term $8bM$ in $G\bmod K$ introduces only the square $q$ modulo $K$. The additional factors in (4) are squares there by (2). Thus the tests at those places exactly agree with the old formal tests.

At every prime of $a$ and $P$, the common $T^\eta$ cancels in $c/d'$. The factor $q^s$ cancels the new $q^s$ arising from $M^s$ after substituting $a=0$ or $a=-b$. The resulting tests are exactly $J_a,J_P$ with the **old** $b_0$. At a prime of $M$, the $B$-side test on $d'n^s$ becomes

$$ J_M\,q^{x+y}T^\eta $$
with $J_M$ computed at $b_0$. At the old auxiliaries the two added factors are squares. At $\mu$ they cancel by (2). This proves the claimed equality of all linear tests, except for $T$ where the test already passed. For each old aggregate linear label, the product of the signs at its old auxiliary primes and its single remaining prime equals the original Jacobi sign. For the $a$ label this uses additionally $(J_a/T)=1$.

## Recovery of the aggregate exponents

For each $y_0\in W_0$, its transfer (4) is locally admissible except possibly at the old auxiliary primes and the three remaining linear primes. The failure bits at each remaining prime are the sums of the old auxiliary failure bits for that label. Write $\eta_R$ for the old independent functionals and $p_R$ for the remaining linear prime paired with each $R\in\mathcal L$.

Pair any actual Selmer element $x'$ with (4) by the Hilbert-symbol pairing of [SelmerDescent.md, §§2,6](../conditional/SelmerDescent.md). Local isotropy and global reciprocity yield

$$
 \sum_{R\in\mathcal L}
 \bigl(\nu_R(c_{x'})+\nu_{p_R}(c_{x'})\bigr)\eta_R(y_0)=0
 \qquad(y_0\in W_0).
$$

Independence therefore ties each old auxiliary exponent to its remaining prime. Together with (3) this puts $x'$ in the aggregate image (4), for some formal vector. The preceding comparison, now read in reverse, proves that this vector belongs to $W_0$ and passes the old auxiliary tests. Their common kernel has dimension three. Conversely the three independent distinguished elements are present by the original torsion and covering arguments, so the dimension is exactly three.

## What remains analytic

[Achenjang–Woo, Theorem A](https://arxiv.org/pdf/2611.16062#page=3) produces the four linear primes together with $K$ unconditionally. In fact in variables $X=a-b,Y=b$ one can take a common congruence step divisible by $b_0mT^2$ in both coordinates, and adjust the residue classes to satisfy the conditions above. Then $K=X^2+2Y^2$ has their required form. Their theorem does **not** deliver the other two simultaneous primes $H,g$. Neither the cancellation nor local solubility at the controlled places proves their existence. The result above shows precisely that no further Legendre-symbol hypothesis is needed if that seven-value problem is solved.
