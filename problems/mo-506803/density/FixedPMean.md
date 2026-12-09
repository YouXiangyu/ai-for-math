# Uniform weighted upper bound with the sum $P=a+b$ fixed

## Statement

Let $D>0$ be fixed, $z=(\log X)^D$, $L=\log\log X$, and $P\asymp X$ be a positive integer. Put $\mu=a-b$. Consider all positive integer pairs, including nonprimitive pairs, with $a+b=P,\ a>3b>0$, and prescribe $\mu$ in one residue class modulo an odd integer $Q\le X^{1/2}$. Suppose each prime of $Q$ exceeds $z$, is coprime to $P$, and the prescribed class satisfies $\mu\equiv P$ or $-P$ modulo that prime. The sign may vary from prime to prime. In particular this covers $Q=Q_aQ_b$ in the [disjoint-support construction](DisjointSupports.md), using only the divisibilities at the row primes. Additional restrictions such as exact valuations can be dropped for this nonnegative upper bound. No congruence modulo 24 is required at the primes of $Q$. In particular the three additional primes $T\equiv23,13,17\bmod24$ dividing $a$ may also be included in $Q$ if they exceed $z$. At these primes one still has $\mu\equiv-P\bmod T$.

Let $r=1*\chi_{-4}$, and let $\omega_{\le z}$ count distinct prime divisors at most $z$. Then, uniformly in $P,Q$ and the indicated class,
$$
 \sum_{\mu}
 r(\mu)\,r(H)\,2^{\omega_{\le z}(ab\mu HKG)}
 \ \ll_D\ \frac{X}{Q}(1+L)^C,                                             \tag{1}
$$
for an absolute fixed $C$, with the implied constant also allowed to depend on the fixed comparability bounds for $P/X$. A factor $2^{\omega_{\le z}(P)}$ was deliberately left out of (1) and can be placed outside the sum. Normalizing $r$ as the number of ordered signed sums-of-two-squares representations multiplies the estimate by 16. The same estimate holds if one omits any fixed finite set of primes from both $r$-arguments.

## 1. Encoding the small-prime weight in one integer sequence

We have
$$
 a=(P+\mu)/2,\quad b=(P-\mu)/2,\quad
 2H=(\mu+P)^2-2P^2,\quad
 2K=3\mu^2-2P\mu+P^2,\quad 2G=\mu^2+2P\mu+3P^2.
$$
Enlarge the range of $\mu$ to $P/2<\mu<P$ with $\mu\equiv P\bmod2$ and the prescribed congruence modulo $Q$. In this range all the displayed arguments are positive. There are $Z=P/(4Q)+O(1)\asymp X/Q$ terms, on a progression of step $2Q$. We allow arbitrary common factors of $\mu,H$. At 2 we have $r(2^e)=1$.

Put $\mathscr G=ab\mu HKG$. For a positive integer $t$ write $t_{\mathrm{odd}}$ for its odd part. Define
$$
 c_\mu=(\mu H)_{\mathrm{odd}}\prod_{\substack{2<p\le z\\p\mid\mathscr G}}p^2,\qquad
 f(p)=1+\chi_{-4}(p),\qquad f(p^j)=2(j+1)^2\quad(j\ge2),
$$
and extend $f$ multiplicatively with $f(1)=1$. Importantly $f$ is fixed, independent of $X,P,Q,z$. Write $i=v_p(\mu), j=v_p(H)$. At any odd prime the two $r$-factors have product at most $(i+1)(j+1)\le(i+j+1)^2$. When $i+j=1$ their product is exactly $1+\chi_{-4}(p)$. At odd small primes dividing $\mathscr G$ the exponent in $c_\mu$ is increased by two, so the local factor of $f$ majorizes **twice** the original product even when $i+j=0$. This treats repeated common factors without any primitivity assumption. The missing factor at 2 is at most two. Consequently the summand in (1) is at most $2f(c_\mu)$ on all pairs.

For a fixed set of omitted primes one instead deletes them from $(\mu H)_{\mathrm{odd}}$ **and** from the product defining $c_\mu$, and pays at most a fixed factor $2$ per omitted prime. This also handles the possibility that the full $r$-value at an omitted prime would have vanished.

## 2. Divisibility densities, including repeated roots

We verify [Chan–Koymans–Pagano–Sofos, Definitions 1.1, 1.2, 1.6 and Theorem 1.9](https://research-explorer.ista.ac.at/download/19363/20889/2025_JourNumberTheory_Chan.pdf#page=3) directly. The sequence consists of positive integers $c_\mu\ll X^{21}\ll Z^{43}$, since $\mathscr G\ll X^9$. The function $f$ satisfies their growth conditions, for example $f(n)\le\tau(n)^3$ and $f(p^j)\le8^j$. For each $l\ge1$, the condition $l\mid c_\mu$ is periodic modulo $l$ in the progression index. This follows prime power by prime power: the added exponent at $p$ depends only on the reduction modulo $p$, and $p^j\mid\mu H$ depends only on reduction modulo $p^j$ at odd primes. Define $\beta(l)$ to be its density in one period. By the Chinese remainder theorem $\beta$ is multiplicative and
$$
 \#\{\mu:l\mid c_\mu\}=\beta(l)Z+O(l).
$$
This gives the required uniform estimate for $l\le Z^{1/4}$. A single countable ambient sequence can be used by tagging each progression and its indices with the integer parameters and the finite set of small primes, and letting each weight select the relevant progression.

At $p=2$, at a deleted prime, or at $p\mid Q$, all positive-power densities are zero. Indeed $\mu\equiv\pm P\bmod p$ at the row primes gives $H\equiv P^2$ or $-P^2\bmod p$, both units, and $p>z$. At every other odd prime the variable is uniform modulo every power of $p$.

* If $p>z$ and $p\nmid PQ$, the root $\mu=0$ is disjoint from the simple roots of $H$. Hensel lifting gives
$$
 \beta(p^j)=\frac{2+(\frac2p)}{p^j},\qquad j\ge1.
$$
* If $p\mid P$ or $p\le z$, we still have $\beta(p)\le 9/p$ for $p>3$: the polynomial $\mathscr G$ in $\mu$ is of degree nine with leading coefficient a unit outside 2 and 3. For uniform decay, the number of solutions to $x^2\equiv 2P^2\bmod p^k$ is at most $2p^{\lfloor k/2\rfloor}$ even for $p\mid P$. If the right side is zero modulo $p^k$, solutions are multiples of $p^{\lceil k/2\rceil}$. Otherwise, writing the valuation of $2P^2$ as $2s<k$, division by $p^{2s}$ gives at most two unit square roots modulo $p^{k-2s}$, each with $p^s$ lifts for the divided variable. Hence the density of $p^k\mid H$ is at most $2p^{-k/2}$. For $p^j\mid\mu H$, one must have $v_p(\mu)\ge j/3$ or $v_p(H)\ge2j/3$. After allowing the extra exponent two we obtain
$$
 \beta(p^j)\le\min\{1,3p^{-(j-2)/3}\}\qquad(j\ge3).
$$
This last decay also holds at 3, irrespective of any identically vanishing factor of $\mathscr G\bmod3$.

Monotonicity in $j$, the decay estimate and Mertens' theorem give all conditions on the density functions, uniformly in the varying parameters. In particular one can take a fixed bound for the small primes in Definition 1.1 and absorb $p=3$ into it.

## 3. Estimating the Euler bound

The cited upper bound gives
$$
 \sum_\mu f(c_\mu)
 \ll Z\prod_{p\le Z}
 (1-\beta(p))\left(1+\sum_{j\ge1} f(p^j)\beta(p^j)\right)
$$
with the factors $1-\beta(p)$ for finitely many small primes omitted as in that theorem. At ordinary primes the first-order logarithm of this expression, apart from $\log Z$, is
$$
 \frac{\chi_{-4}(p)(2+(\frac2p))}{p}+O(p^{-2}).
$$
Summed over the full prime range this is bounded by convergence of the reciprocal prime sums for the two nonprincipal characters $\chi_{-4}$ and $\chi_{-4}(\frac2\cdot)$. Deleting the exceptional primes and estimating their local factors loses at most
$$
 \exp\left(O\left(1+\sum_{p\le z}\frac1p+\sum_{p\mid PQ}\frac1p\right)\right)
 \ll_D (1+L)^C.
$$
Indeed at every exceptional prime larger than 3 the local contribution is $1+O(1/p)$ by using $\beta(p^j)\le\beta(p)$ through $j=8$ and the geometric decay thereafter. At 3 the geometric decay gives an absolute bound. For the divisor sum over $PQ\ll X^{3/2}$ one may split at $(\log X)^2$ and use Mertens below this threshold and $\omega(PQ)=O(\log X)$ above it. This proves (1), including uniformity for highly divisible $P$.

For any coefficients $E(P)$, a direct consequence for a middle-divisor error is
$$
 \sum_{P\asymp X}|E(P)|\,2^{\omega_{\le z}(P)}
 \sum_{\mu} r(\mu)r(H)2^{\omega_{\le z}(ab\mu HKG)}
 \ll_D \frac{X}{Q}(1+L)^C
 \sum_{P\asymp X}|E(P)|\,2^{\omega_{\le z}(P)} .
$$
This does not estimate the last one-variable sum or assert a lower bound for the original weighted family.
