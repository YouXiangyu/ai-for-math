# Six possible local failures and an absolute Selmer-dimension bound on the same slopes

**Joint bound.** For each fixed positive squarefree $n$ coprime to $290$ and every finite local cutoff, there are infinitely many distinct primitive rational slopes on which the covering passes at the chosen places, at infinity and at the primes of $n$, has at most **six** actual failed local places overall, and the full two-Selmer dimension of its Jacobian is at most **10000050**. No low-corank BSD theorem or prime-value conjecture enters this simultaneous bound. The dimension constant is deliberately loose. This result is complementary to the much smaller dimension bound $21$ with up to eighteen further prime tests on a different family. Neither gives a universally successful fibre.

We use the negative quartic base, the coefficient-prime elimination of [CoefficientPrimeBlock.md](CoefficientPrimeBlock.md), and the binary weighted sieve in [MarkedSieve.md, Sections 1 and 4–5](../density/MarkedSieve.md). The latter already gives six failures alone. The additional issue is to prevent the moving *unmarked* prime factors from being arbitrarily numerous while preserving its strict numerical margin.

## 1. Two sifting intervals

Let $Y<x,y<2Y$, $X=Y^2$, with the fixed primitive congruences just described. Enlarge the finite support by an absolute constant cutoff $Q_0$ to be chosen below and all the user's requested places. At any added $p\ge23$ outside $n$ prescribe the reduction to avoid every factor of $ab(a+b)(a-b)HKG$, which is possible by the root count in the companion note. At the primes of $n$ the choices there have already been made. Thus the only primes in the enlarged fixed support which may divide this product while not being coefficient primes are in the absolute set below $23$.

Fix the following constants:
$$
 \theta=0.995,\quad D=X^\theta,\quad v=13,\quad w_0=0.37,\quad
 u=v/(v-w_0),\quad z=D^{1/v},\quad y_0=D^{1/u},\quad
 \eta=10^{-6},\qquad z_s=X^\eta .
$$
The symbol $y_0$ is a sieve endpoint and is not the second coordinate. At primes less than $z_s$ outside the fixed support, exclude **all** roots of $ab(a+b)(a-b)HKG$ and the origin. At primes in $[z_s,z)$ use only the original marked directions and the origin, exactly as in the negative-quartic sieve. Let $g_s(p)$ and $g(p)$ be their complete local densities, and $V_s=\prod_{p<z_s}(1-g_s(p))$, with fixed primes omitted. Let $V_1(t)=\prod_{p<t}(1-g(p))$ use the original primary forbidden densities at all nonfixed primes. The new baseline size for relative estimates is
$$
              X_0 V_s V_{\rm mid},\qquad V_{\rm mid}=V_1(z)/V_1(z_s),
$$
with $X_0\asymp_{n,\mathrm{cutoff}} X$ the initial box count. This is $\gg_{n,\mathrm{cutoff}} X(\log X)^{-C}$ for an absolute constant $C$ by the elementary prime harmonic bound. As before, the primary marked and other root counts both have mean $3/2$.

## 2. A lower and upper small-prime sieve of limited support

Outside a fixed absolute $Q_0$ we have $g_s(p)\le20/p$ by degree. Choose $Q_0$ so large that $g_s(p)<1/2$ there, and $\sum_{t<p\le t^2}g_s(p)\le20$ whenever $t\ge Q_0$. The latter follows from Mertens and $\log2<1$. Omitting additional fixed primes only improves these bounds.

Partition the small prime range into bands with endpoints $z_s^{2^{-j-1}},z_s^{2^{-j}}$, $j\ge0$, stopping at $Q_0$. The last partial band also has harmonic mass at most $20$. On band $j$, apply Bonferroni through the even order $r_j=700+2j$ for an upper weight $U_j$ and through $r_j+1$ for a lower weight $L_j$. The upper weights are nonnegative. Valid upper and lower weights for the full small sieve are
$$
       \prod_j U_j,\qquad
       \prod_j U_j-\sum_j(U_j-L_j)\prod_{i\ne j}U_i.
$$
The inequalities follow pointwise by telescoping the difference from the unsifted-survival indicator, which is the product of the individual band indicators. The resulting squarefree coefficients have absolute value at most one: in the difference terms only one band has degree $r_j+1$, whereas the upper product has no such band. Every modulus $e$ satisfies
$$
        e\le z_s^{\sum_{j\ge0}(701+2j)2^{-j}}
          =z_s^{1406}=X^{0.001406}. \tag{1}
$$

In the independent complete-residue model the true survival factor $V_j$ of each band is at least $\exp(-40)$. The expected difference between its upper and lower weights is at most $20^{r_j+1}/(r_j+1)!$. Using $k!\ge(k/e)^k$ bounds the sum of the relative discrepancies by less than $\exp(-1701)$ (already $20e/701<0.078$). Multiplying the band expectations and using the displayed telescoping lower weight bounds the full relative discrepancy by
$$
                         \delta=\exp(-1700). \tag{2}
$$
This applies equally when imposing any other conditions on primes at least $z_s$, since their complete local measures are independent of the small bands.

## 3. The upper and lower primary sieves after pre-sifting

For clarity apply the ordinary DHR upper and lower inequalities to the sequence which has actually survived the full small sieve. For each primary divisor $d$ its mass differs from $X_0 V_s g(d)$ by at most
$$
    \delta X_0 V_s g(d)+
       O\!\left(\sum_{e\le X^{0.001406}} |r(d,e)|\right), \tag{3}
$$
where lattice errors $r(d,e)$ include the bounded choices of local roots, origin terms and cosets. This follows by applying the two small-sieve bounds in Section 2 term by term. The same holds with an additional distinguished marked or other prime of the Richert sum; include its local main density as a factor and its modulus in the lattice count. The primes in the credit interval extend down only to $D^{1/(13\cdot10000)}$, which still exceeds $z_s$.

The multiplicative $\delta$ error in (3) cannot be discarded separately for every $d$ without summation. Here all primes of the primary sieve are at least $z_s$, and
$$
       \sum_{z_s\le p<X} g(p)\le13(\log(1/\eta)+1)<193
$$
for large $X$, by the root bound and Mertens. Consequently the complete DHR error weight $\sum_d4^{\omega(d)}g(d)$, divided by $V_{\rm mid}$, is at most $\exp(6\cdot193)<\exp(1160)$, by an Euler product. The corresponding bound also applies to the ordinary Selberg upper weights after squaring, whose number of divisor-pair terms at a squarefree modulus is at most $3^{\omega(d)}$. Removing the distinguished prime changes the products by $1+o(1)$. The extra prime sums in Richert's upper integral or credit are bounded, for example by $200$, using degree and Mertens over the same range. Thus the normalized contributions from (2) over all the required inequalities are less than $10^{-6}$ for large $X$. This explains why the error of the auxiliary sieve can be a sufficiently small **fixed** constant.

The geometric discrepancies in (3) are negligible. For one of the at most $O(X^{0.001406}(\log X)^C)$ small-modulus lattice terms, its intersection with any primary lattice has shortest-vector length at least that of the primary lattice. Drop the small condition only in estimating this minimum. All primary forms are the three quartics with no rational projective root. The sum of discrepancies for the primary lattices, including the weight and a possible singled-out prime with total modulus at most $D$, is $O((D+Y\sqrt D)(\log X)^C)$ by the shortest-vector proof in Section 4 of the linked sieve. The same argument for a coset applies after the extra lattice intersection; only a nonempty coset contributes, and its main area is its exact density. The total error with the small lattices is therefore
$$
 O\!\left(X^{0.001406}(X^{0.995}+X^{0.9975})(\log X)^{C'}\right)=o(X_0 V_s V_{\rm mid}).
$$
The vanishing of the extra linear factor when $y=0$ is harmless here. It was only inserted at the restricted level (1), and is never used as the nonzero polynomial in the primary shortest-vector bound.

For the small-$s$ Selberg bound in the upper integral no new asymptotic constant is needed. Write $h(p)=g(p)/(1-g(p))$, supported outside the fixed set, and let $G(R)=\sum_{d<R}\mu^2(d)h(d)$. The truncated sum $G_{\ge z_s}(R)$ omits integers with a prime factor below $z_s$. Positivity gives
$$
   G(R)\le\prod_{p<z_s}(1+h(p))\,G_{\ge z_s}(R)
        =V_1(z_s)^{-1}G_{\ge z_s}(R).
$$
Hence the upper bound $1/G_{\ge z_s}(R)$ relative to $V_{\rm mid}$ is bounded by $1/(G(R)V_1(z))$, exactly the old normalization. Take $R=\sqrt{D/p}$ in the range $R\le z$. The earlier $13/s^2$ bound therefore remains valid. For the ordinary DHR part, removing all small sieve primes from the primary prime set can only improve the sieve-dimension inequality with upper dimension $2$. The fixed-parameter error in the sieve functions tends to zero for each fixed $n$ and cutoff.

## 4. Passing the strict threshold

In the earlier integral bound the parameters $z,y_0$ are now powers of $D$ rather than $X$. After the substitution $s=v(1-\log p/\log D)$ both integrals have unchanged endpoints and weights. The polynomial satisfies $|H(K/9)G|\ll X^6$, so its logarithmic cost changes only from $6u$ to $6u/\theta$ (here $H(K/9)G$ denotes the product). Using the integer-enclosed bound $7.9416344$ from the primary sieve, the modified bound before the negligible and small fixed errors is at most
$$
 7.9416344+6\frac{13}{13-0.37}(1/0.995-1)<7.974 .
$$
There is therefore still a fixed positive margin below $8$. In the preliminary positive weight, $8-6u/\theta$ is positive. The comparison (3), applied to the main count, the positive integral and the credit, contributes less than the margin. Thus $\gg X_0 V_s V_{\rm mid}$ inputs survive with at most seven primary marked factors counted with multiplicity.

Nonprimitive inputs beyond $z$ and repeated marked factors in $[z,y_0)$ are discarded by the same absolute upper bounds $O(Y^2/z+Y\sqrt{y_0}+y_0)$; they save a power of $X$ since $y_0=X^{\theta/u}$ and $u>1$. Below $z$ the appropriate origin tests already enforced primitivity. Repetitions above $y_0$ are paid for with multiplicity in the logarithm. The three separate Jacobi signs are positive by the fixed progression, so the number of counted negative signs with multiplicity is even in each group. At most six marked factors, and hence at most six local failures, remain.

All prime divisors of the full product $ab(a+b)(a-b)HKG$ outside the fixed set exceed $z_s$. Its absolute value is $O(Y^{20})=O(X^{10})$, so the number of distinct such primes is at most $10/\eta+1$ for all sufficiently large $X$. The fixed-prime prescriptions prevented any additional prime $p\ge23$ outside $n$ from dividing this product. At the at most fifteen exceptional factors of $n$ keep at most two valuation bits. At odd moving primes away from $2n$ keep at most one; the finitely many uncontrolled small external primes below $23$, both dyadic bits and both real sign bits are more than covered by the remaining constant in $10/\eta+50$. All other coefficient-prime coordinates are eliminated by the explicitly invertible block of the companion note. This proves the displayed absolute bound $10000050$. The unbounded primitive pairs give infinitely many slopes, since their positive rational ratio uniquely determines the negative slope and has only one primitive positive representative.
