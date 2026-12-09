# An adaptive high-moment bound for the medium prime factors

This note addresses the local conditions on a changing set of slopes. It does not address the small-prime initialization, the large-prime equidistribution step or the final Selmer rank. The bound below is uniform in the subset remaining after earlier choices.

## 1. Uniform estimate for arbitrary weights

Let $Y$ tend to infinity, $D>1$ be fixed, $z=(\log Y)^D$, and $\mathcal C$ be the integer points of a box of side lengths comparable with $Y$. A nonnegative weight $w$ on $\mathcal C$ has mass $W>0$ and satisfies
$$
 \frac{|\mathcal C|\sum w^2}{W^2}\le \exp(B),\qquad B=o(\log Y). \tag{1}
$$
The unweighted special case is any subset of size at least $|\mathcal C|\exp(-B)$. The weight is otherwise arbitrary. Write $\mathbb E_w$ for averaging with this weight.

For every prime $p$ in $z<p\le Y^{1/5}$ let $I_p:\mathbb F_p^2\to[0,1]$ be any function with complete mean $\mu_p$. Fix a constant $\delta>0$. In a dyadic block $P<p\le2P$ intersected with this range, the number $m$ of primes satisfying
$$
 \mathbb E_w I_p\le\mu_p-\delta
$$
obeys
$$
 m\ll_\delta k\exp(B/k),\qquad
 k=\left\lfloor\frac{\log Y}{4\log(2P)}\right\rfloor . \tag{2}
$$
Here we take $z/2\le P\le Y^{1/5}$, so $k\ge1$ for all sufficiently large $Y$. The same bound holds for upward deviations by replacing $I_p$ by $1-I_p$. In particular
$$
 \sum_{\text{deviating }p}\frac1p
 \ll_\delta (\log Y)z^{-1+o(1)}. \tag{3}
$$
These bounds are uniform in $w$, the functions, and the box subject to the stated comparability and a common upper bound in (1).

**Proof.** For the set of $m$ deviating primes write
$$
 T(a,b)=\sum_{p\ \mathrm{deviating}}(\mu_p-I_p(a,b)).
$$
Then $\mathbb E_w T\ge\delta m$. Jensen's inequality applied to $|T|^k$ and Cauchy–Schwarz give
$$
 (\delta m)^{2k}\le
 \left(\mathbb E_w|T|^k\right)^2
 \le \exp(B)\,\mathbb E_{\mathcal C} T^{2k}. \tag{4}
$$
For the complete-residue model take mutually independent uniform variables in $\mathbb F_p^2$, one for each prime, and let $T_0$ be the corresponding sum. Any monomial in the expansion of $T^{2k}$ is bounded in absolute value by $1$ and is periodic in the two coordinates modulo the product $Q$ of the distinct primes in that monomial. This includes all repeated-prime terms. By CRT its complete mean is the expectation of the corresponding monomial for $T_0$. Since $Q\le(2P)^{2k}\le Y^{1/2}$, averaging over the full box instead costs $O(Q/Y)$, by partition into complete blocks with boundary strips. The expansion has $m^{2k}$ ordered terms, so
$$
 \mathbb E_{\mathcal C} T^{2k}
 \le \mathbb E T_0^{2k}+ O(Y^{-1/2}m^{2k}). \tag{5}
$$

The independent centered summands of $T_0$ lie in $[-1,1]$. By convexity of the exponential, each has moment generating function at most $\cosh t\le\exp(t^2/2)$. Hence $\Pr(|T_0|\ge u)\le2\exp(-u^2/(2m))$ when $m>0$. Integrating the tails gives
$$
 \mathbb E T_0^{2k}\le2(2m)^k k!\le(4mk)^k .
$$
The case $m=0$ is immediate. In (4)–(5) the relative error coefficient is $O(\exp(B)\delta^{-2k}Y^{-1/2})=o(1)$ uniformly, because $k\ll\log Y/\log z=o(\log Y)$. Absorbing it gives (2). As $k\ge\log Y/(8\log(2P))$, one has $\exp(B/k)\le(2P)^{8B/\log Y}$. Divide (2) by $P$ and sum the geometric bound on dyadic blocks to get (3). This proof uses no independence of primes measured on the selected subset itself.

## 2. Application to the projected quartic equations

Put
$$
 H=a^2-2ab-b^2,\qquad K=(a-b)^2+2b^2,\qquad G=(a+b)^2+2a^2 .
$$
Take $I_p$ to be the indicator of
$$
 ab(a-b)(a+b)HKG\ne0,\qquad
 \chi_p(-GH)=\chi_p(KH)=1
 \quad\text{in }\mathbb F_p .
$$
Then $\mu_p=1/4+O(p^{-1/2})$ with an absolute constant. On $b\ne0$ use $t=a/b$, which is uniform on the affine line. Outside the at most nine forbidden roots, the indicator is
$$
 \frac{1+\chi_p(-GH)+\chi_p(KH)+\chi_p(-GK)}4
$$
at $(t,1)$. Each of the last three polynomials is a squarefree quartic for $p>3$ by the discriminants and pairwise resultants of $H,K,G$. The quadratic-character Weil bound gives the claim. For large $Y$ we have $\mu_p\ge3/16$ throughout the range. Using $\delta=1/16$ in (2), all but the exceptional primes there preserve at least $1/8$ of the current mass. This is a constant loss at each step.

The condition enforced at the accepted prime is exactly the unit test for $\alpha=(-GK,HK)$ at a twisting prime $p\nmid6ab(a-b)(a+b)HKG$, since $-GK$ differs from $(-GH)(KH)$ by the square $H^2$. Thus the same argument applies to the non-pivot twisting primes of [PrimeTwist.md](PrimeTwist.md).

## 3. Successive filtering and the count of exceptional integers

For a given scale $Y$, start from any weight satisfying (1) with bound $B_0$. Intersect its support successively with the $I_p=1$ sets of the medium prime factors of an integer $n\le N$, in increasing order. Consider at most $R$ steps, with
$$
 B_0+2R\log8=o(\log Y). \tag{6}
$$
After $j$ successful steps the mass is at least $8^{-j}$ times its initial value, and the sum of squared weights has not increased. Thus (1) still holds with $B=B_0+2R\log8$. For indicator weights the sharper $B_0+R\log8$ is sufficient.

For clarity, the following hypothesis specifies exactly how adaptive dependence is allowed in counting integers. For a fixed complementary integer $d=n/p$ and a dyadic block $P<p\le2P$, the possible weights just before testing $p$ must belong to a family of at most $J$ choices determined without the value of $p$. Each such weight must satisfy (1) with the common bound in (6). This holds with $J\le R+1$ for the increasing-order procedure when the initial weight is determined by the other prime factors. In fact, for fixed $d$ list the at most $R+1$ prefixes of its ordered medium factors. Discard any prefix after a failure. The weight at a first failed test of $p$ must come from one of the remaining prefixes. A bounded number of additional classes, such as dependence on $p\bmod24$, costs just that factor in $J$. A weight chosen arbitrarily after inspecting the tested prime would not meet this hypothesis.

For a first failure in $P<p\le2P$, sum (2) over the at most $N/P$ complementary integers $d$ and their lists of at most $J$ weights. There are at most
$$
 \ll N J(\log Y) P^{-1+8B/\log Y}
$$
such integers, even counting repetitions. Summing the dyadic blocks yields the relative bound
$$
 \frac{\#\{n\le N:\text{a first medium failure occurs}\}}N
 \ll J(\log Y)\,z^{-1+o(1)}. \tag{7}
$$
This is a deterministic count, not conditioning on an independence assertion about prime factors of $n$.

For example let $\lambda=\log\log N$ and consider $O(\lambda)$ predetermined scales with $\log\log Y\ge c\lambda$ for some fixed $c>0$. Take $R=O(\lambda)$, $J$ polynomial in $\lambda$, and $B_0=o(\log Y)$ uniformly across the scales. The sum of (7) over these scales is $o(1)$ for every fixed $D>1$. Thus the medium step holds simultaneously at the admissible scales for all but $o(N)$ integers in this setup. One may select a scale afterwards using a condition on the other parts of $n$. The argument does not assert that a suitable scale or a suitable initial slope family exists.

## 4. Uniformity for a further event

The same proof works for a family of at most $J$ alternative filters chosen before the current prime is tested. For instance, take a disjoint family of row congruences or previous masks, retaining only those for which (1) holds. A union bound costs at most $J$ as in (7). For a predicate depending on the tested prime through auxiliary characters, one must either bound the number of different previous masks or apply a separate equidistribution argument for those characters. The box-period estimate (5) applies directly only when the current filter is a function of $(a,b)\bmod p$.
