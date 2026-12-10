# Sharp order of rationally soluble coefficients on one fixed Nakao slope

Let $C_{n,k}$ be the distinguished genus-one fibre at slope $k$. Using the 27 November 2026 revision of Bartel–Morgan's Selmer distribution theorem and the cited low-corank BSD implication, one has
$$
 \#\{1\le n\le X:\ n\ \text{squarefree},\ (n,290)=1,\ n\equiv2\bmod3,\
          C_{n,39/14}(\mathbb Q)\ne\varnothing\}
 \asymp \frac{X}{(\log X)^{3/4}}.                                  \tag{1}
$$
Every coefficient counted gives an integer point on the original quartic after clearing denominators, and lies outside $3u^2+v^2$. The upper bound of this same order applies to every fixed smooth rational slope, as proved in [the fixed-slope local bound](OptimalLocalFamily.md). Formula (1) therefore attains the optimal order for *actual rational points* on one fixed slope. The constants depend on that slope and on the fixed local family below.

## The fixed torsion class and its field

At $k=39/14$ use the curve $E:Y^2=X(X+A_0)(X+B_0)$ from [the explicit calculation](AllSubsetProducts.md). Write $E_n$ for its quadratic twist. The normalized target $\zeta$ is the Kummer pair $(-GK,HK)$, obtained from $(-UV,nUH)$ by adding the image of rational two-torsion on $E_n$. Thus $\zeta$ belongs to the rational Kummer image precisely when the original fibre has a rational point. This fixed class lies in $H^1(\mathbb Q,E[2])$, canonically identified across quadratic twists because $E[2]$ is rational. Its trivializing field is
$$
 L=\mathbb Q(\sqrt{-113\cdot5851},\sqrt{113\cdot233}),\qquad [L:\mathbb Q]=4 .
$$
The two square classes are independent by the primes $5851$ and $233$.

Let $\Sigma$ consist of $\infty,2,29$ and all odd prime divisors of $A_0B_0(A_0-B_0)$. Thus $1049\notin\Sigma$, and every prime ramified in $L$ is in $\Sigma$. Let $b$ prescribe the local square class of the positive number $1049$ at every place of $\Sigma$. In Bartel–Morgan's notation the family $\mathcal F_L^b$ consists of the squarefree integers with this fixed profile and whose primes outside $\Sigma$ split completely in $L$. It contains $1049$. Every member is positive, prime to $290$, and $2\bmod3$, because the local conditions include $\infty,2,3,5,29$. The prescribed units force coprimality to the other finite members of $\Sigma$ too. Their counting result gives
$$
 \#\{d\in\mathcal F_L^b:d\le X\}\sim c_b X(\log X)^{-3/4},\qquad c_b>0 .
$$
This is an arithmetic family ordered by the size of the integer. The reference is [Bartel–Morgan, Proposition 3.2 and their use of (3.2) in Theorem 7.4](https://arxiv.org/pdf/2508.14026#page=42).

## Verifying the hypotheses of the distribution theorem

The primes 13 and 7 form a strict $2$-structure. Indeed, order the roots as $-A_0,-B_0,0$. At 13 the first difference with 0 has valuation one and the other two differences are units. At 7 the second difference with 0 has valuation one and the others are units. This follows from $U=39\cdot53$, $V=14\cdot25$, $K=9\cdot113$, $G=5851$ and $A_0-B_0=233^2$. The class $\zeta$ is unramified at 13 and 7. Consequently their Condition 5.1 holds by [Example 7.11 and Proposition 7.12(1)](https://arxiv.org/pdf/2508.14026#page=44).

Their systematic subspace $S_b$ consists of the classes in $H^1(L/\mathbb Q,E[2])$ satisfying the fixed local conditions of $E_{1049}$ at $\Sigma$. Every such class belongs to $\operatorname{Sel}_2(E_{1049})$: away from $\Sigma\cup\{1049\}$ it is unramified at a good prime, and it is trivial at 1049 since 1049 splits completely in $L$. The full Selmer group at the seed has dimension three by the [explicit independent certificate](verify_coreless_products.py). Its two torsion images have independent valuation vectors at 1049, while $\zeta$ is locally trivial there and globally nonzero. It follows that $S_b=\langle\zeta\rangle$. The parity of the full Selmer dimension in this profile is odd by the seed and [Bartel–Morgan, Corollary 2.5](https://arxiv.org/pdf/2508.14026#page=6).

All hypotheses are therefore satisfied with genus $g=1$, $\dim S_b=1$ and parity correction $m_b=0$. Their distribution gives, in this same $\mathcal F_L^b$, the limiting proportion
$$
 \alpha(0)=\prod_{j\ge1}(1+2^{-j})^{-1}>0.41
$$
for full Selmer dimension three. Every member has $\zeta$ in its Selmer group: this holds at $\Sigma$ by the seed, at the prime factors of the twist by complete splitting, and at every other good place by unramifiedness. These deductions use [Theorem 5.47 and the proof of Theorem 7.4](https://arxiv.org/pdf/2508.14026#page=42).

For the counted dimension-three twists, quotienting by the rational 2-torsion leaves one dimension. [Colliot-Thélène–Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6) gives vanishing of $\Sha(E_n)[2]$, so $\zeta$ has a rational Kummer preimage, as required. Applying the lower bound in this restricted subfamily and the general fixed-slope upper bound proves (1). This argument invokes the recent low-corank result at those particular twists; it does not assume finiteness of $\Sha$ for all quadratic twists.
