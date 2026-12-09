# Marking only relevant roots in a weighted sieve

This note concerns the quantifier **for every fixed admissible $n>1$**. No simultaneous-prime conjecture or low-corank BSD theorem is used in these upper bounds. We use the ordinary upper and lower DHR sieves on integer sequences, and Frobenius densities for fixed number fields.

For any prescribed finite cutoff, the following four assertions hold on **potentially different infinite sets of slopes**. The targets pass at the places up to the cutoff, the primes of $n$, and infinity.

1. In the progression of [BoundedDefect.md](BoundedDefect.md), one can reduce the number of remaining prime tests to **18** and simultaneously the Jacobian's full $2$-Selmer dimension to **21**.
2. A different marking gives infinitely many slopes with $2$-Selmer dimension at most **17**, with no guarantee that the covering is locally soluble.
3. Another marking bounds the number of actual failed local places by **12** in this progression.
4. On a separate quadratic base change, there are infinitely many slopes with at most **six** actual failed local places. No assertion about small Selmer dimension on these particular slopes follows.

Zero failures and sufficiently small Selmer dimension are still required on the same slope. A local failure at one slope excludes only that slope.

## 1. A version of Richert's argument with a credit for the other roots

Use $X$ as the scale of the number of parameters, with the fixed region and congruence density absorbed into a constant. All polynomials and initial moduli are fixed as $X$ tends to infinity. Let $F$ denote the positive product being studied, $F\ll X^\mu$. Outside a fixed finite support the roots on reduction modulo $p$ are partitioned into marked and other roots. The variable $C$ counts **marked prime factors with multiplicity**. In the binary case, roots are projective directions and we retain primitive pairs, as explained below.

Assume the mean numbers of marked and other roots over primes are $k$ and $l$. More precisely their prime sums have main terms $k\,\mathrm{Li}(x)$ and $l\,\mathrm{Li}(x)$ with errors $O_A(x/(\log x)^A)$ for every fixed $A$. In all applications these are Chebotarev counts in finitely many fixed extensions, where the identity of a root and the splitting of one or two quadratic extensions above it determine its label. The implied constants need not be uniform in $n$. An exceptional real zero for a fixed field does not alter this asymptotic.

Let $\kappa$ be an integer at least $k$ and let $f_\kappa,F_\kappa,\beta_\kappa$ be the [DHR functions in Booker–Browning, (7)–(8)](https://arxiv.org/pdf/1511.00601#page=5). For the explicit upper and lower inequalities see [Franze–Kao, (19)–(20)](https://arxiv.org/pdf/1812.11280#page=5). Put
$$
 v>\beta_\kappa,\quad 0<w<v-1,\quad u=\frac{v}{v-w},\qquad z=X^{1/v},\quad y=X^{1/u}.
$$
Write $V(z)$ for the product of the local survival densities below $z$. The density of the forbidden event is the number of marked roots divided by $p$, plus $O(p^{-2})$. Mertens and the stated Chebotarev estimates give $V(z)\asymp(\log X)^{-k}$ and the sieve dimension inequality with parameter $\kappa$. We use level $D=X/(\log X)^A$ for a sufficiently large fixed $A$. Denote the main size before sifting by $X_0\asymp X$.

Sift the marked roots below $z$. On a surviving input with no repeated marked prime in $[z,y)$, we have
$$
 C\ \le\ \mu u+o(1)+
 \sum_{\substack{z\le p<y\\\text{marked}}}\left(1-\frac{\log p}{\log y}\right)
 -\sum_{\substack{p\ \text{other}\\p\ \text{in the credit interval}}}
                   \frac{\log p}{\log y}.                                   \tag{1}
$$
Indeed start with $\log F/\log y$. Every marked factor at least $y$ already contributes at least one per unit of valuation. Every other prime in the chosen interval contributes at least its displayed logarithm. We subtract only a single copy. Each term in (1) is determined at the individual input, so a prime may play different roles on different residue classes.

For an integer $r$, sum $r+1$ minus the right side of (1) over survivors. The unweighted surviving count is at least $(f_\kappa(v)+o(1))X_0V(z)$, with positive coefficient $r+1-\mu u$ in every application. At a fixed marked root in the positive sum apply the upper sieve at level $D/p$ with that prime removed. For the negative sum use the lower sieve at a fixed other root with the prime removed, on
$$
 s=v(1-\log p/\log X)\ \in [s_0,s_1]\subset(\beta_\kappa,v).
$$
When $p<z$, the factor $1/(1-g(p))$ arising from deleting its forbidden density $g(p)$ is harmless, and the one forbidden square lift on a nonmarked root is handled in §2. Endpoints are fixed away from $\beta_\kappa$ and $v$, so all primes involved tend to infinity by a power of $X$. All levels in these uses tend to infinity by a power of $X$. Error terms in the sieve functions are uniform on the indicated compact ranges. Below we give a separate elementary upper bound when $s\le2$ in the binary case, so no use with $D/p<z$ is needed in the DHR bounds.

By partial summation over primes and the substitution for $s$, positivity of the sum follows if
$$
 r+1>\mathcal R:=
 \mu u+\frac{k}{f_\kappa(v)}
 \int_w^{v-1}\mathcal U(s)\left(\frac1{v-s}-\frac1{v-w}\right)\,ds
 -\frac{l u}{v f_\kappa(v)}\int_{s_0}^{s_1} f_\kappa(s)\,ds .          \tag{2}
$$
Here $\mathcal U=F_\kappa$ except as specified in §4. The replacement of $X$ by $D$ in the sieve arguments costs $o(1)$ since $\log D/\log X\to1$. We can use either side of the bound on a vanishingly narrow interval about 2, or move the breakpoint to the exact value $\log(D/p)/\log z=2$. All the weights used in this summation are bounded on average, and the total credit for any one parameter is at most $\log F/\log y=O(1)$. Inputs excluded for large square factors have negligible total contribution. Thus if (2) holds there are $\gg X_0V(z)$ retained inputs with $C\le r$. It is the strict inequality in (2) that matters.

## 2. The one-variable sequence

Use exactly the progression, fixed factors and six primitive irreducible residual labels
$$\alpha,\pi,\kappa_0,M,g,h$$
of [the fixed-coefficient argument](BoundedDefect.md), writing $\kappa_0$ for the residual part of $K$ to distinguish it from sieve dimension. The parameter $t$ runs through $1\le t\le X$. Off a fixed set of primes the six polynomials have disjoint simple roots. Enlarge the fixed support and avoid the extra small primes by the same CRT argument when needed. Require the six values to be squarefree. Even in the local-only calculation, where $F$ omits $\alpha$, impose squarefreeness on $\alpha$ too.

At every prime below $z$ forbid the marked roots modulo $p$ **and** the unique lifts to roots modulo $p^2$ of all other roots of the six factors. Their union is disjoint, with at most nine residue classes, each modulo $p$ or $p^2$. For squarefree $d$ the CRT remainder is $O(9^{\omega(d)})$ by counting each progression. One may use the artificial sequence that attaches to $t$ the product of the primes at which its forbidden event holds. This specifies the ordinary sifted counts, while the weights in (1) are taken on the original polynomial values. If one root at a further prime $p$ is required, allow an extra factor of two in the remainder to subtract the unique square lift on the credit interval. Summed over $d\le D$ and, when appropriate, $pd\le D$, all DHR remainder terms are $O(D(\log D)^{C_0})$ for an absolute $C_0$, by the divisor bound for a fixed power of $C^{\omega(d)}$. Taking $A$ large suffices.

The number of inputs with a prime square divisor $p^2$ of any of the six labels for $p\ge z$ is $O(X/z+X^{2/3}\log X)$ with constants depending on the polynomials. Up to $X^{2/3}$ sum the root counts modulo $p^2$. Above it, for $At^2+Bt+C_1=jp^2$ we have $j\ll X^{2/3}$ and
$$ (2At+B)^2-4Ajp^2=B^2-4AC_1\ne0.$$
For each $j$ the number of possibilities is $O(\log X)$ uniformly. If $4Aj$ is a square use the two factors of the fixed nonzero integer on the right. Otherwise count integral ideals of that absolute norm in the real quadratic field, of which there are at most its divisor count, and then generators differing by units. The embeddings of the generator are $O(X)$ and bounded below by a constant times $1/X$. The least unit greater than one in any real quadratic field is bounded away from one. Linear terms have no such large square divisors. This justifies (1) and leaves a squarefree residual product.

## 3. Three choices of local weight and one comparison

A prime in an $A$-side group $\alpha,\pi,\kappa_0$ adds a row to the projection matrix precisely when $(-n/p)=1$. Call this condition active. The $M,g$ groups each add a column for every prime. A prime of $h$ adds one when $(-A/p)=1$, or equivalently $(-nU_0/p)=1$. Here $U_0=a(a+b)$ and $A=nU_0K$. The rank argument in [BoundedDefect, §5](BoundedDefect.md) gives
$$
 \dim\operatorname{Sel}_2(E)\le
 \#\{\text{active }A\text{-side primes}\}+\omega(Mg)+
 \#\{p\mid h:(-A/p)=1\}.                                      \tag{3}
$$
The local failures at residual primes are exactly those in §4 of that note. The following table gives the root means, counting a union of conditions only once.

| Group | All roots | Active row or column | Failed local test | Active or failed |
|---|---:|---:|---:|---:|
| $\alpha$ | 1 | $1/2$ | 0 | $1/2$ |
| $\pi$ | 1 | $1/2$ | $1/2$ | $3/4$ |
| $\kappa_0$ | 1 | $1/2$ | $1/2$ | $3/4$ |
| $M$ | 1 | 1 | $1/2$ | 1 |
| $g$ | 1 | 1 | $1/2$ | 1 |
| $h$ | 1 | $1/2$ | $3/4$ | 1 |

To see the table, a root of an irreducible label has mean multiplicity one by the fixed-point count in Chebotarev and Burnside's lemma. For a condition that a specified nonzero element of its root field be square, the passing proportion with roots counted is one half if the element is nonsquare there. Indeed the corresponding quadratic cover has twice as many fixed points above a passing root and none above a failing one. The same argument for a biquadratic cover gives one quarter for two independent conditions. Ignore finitely many ramified primes, already fixed.

The two rational characters $-1,-n$ are independent for odd squarefree $n>1$. At $K$ the root field contains $\delta=(a-b)/b$ with $\delta^2=-2$. The characters of $-n$ and $nV\sim n\delta$ are independent there. The first is nonsquare since $n$ is odd and squarefree greater than one, and the norm of $n\delta$ (and of its product with $-n$) is a nonsquare in $\mathbb Q$. At $G$ use $\delta=(a+b)/a$ with $nU_0\sim n\delta$. At $H$ put $\epsilon=(a-b)/b$, $\epsilon^2=2$. Then $U_0\sim\epsilon$ and $-1,-nU_0$ are independent, by the negative norm of $\epsilon$. Dividing a label by a fixed constant or making an invertible affine change of variable leaves these field computations intact.

* **Local only.** Omit $\alpha$ from $F$ and mark exactly the local failures. Then $\mu=8,k=11/4,l=9/4$. Formula (2) gives at most 12 actual failed places.
* **Dimension only.** Mark every row or column counted on the right of (3). Then $\mu=9,k=4,l=2$. Formula (2) gives dimension at most 17.
* **Union.** Mark active or failed roots. Then $\mu=9,k=5,l=1$. The total number marked is at most 21. This counts the union and does not give an additional reduction by a full group unless a marked root in that group is known to exist.
* **Joint bound with no preliminary classification of the five local groups.** Mark every root of all labels except $\alpha$, and only active roots of $\alpha$. Here $\mu=9,k=11/2,l=1/2$. Formula (2) gives at most 23 marked prime factors. At least one prime of each of $\pi,\kappa_0$ is inactive by their imposed negative Jacobi symbols. Thus (3) gives dimension at most 21. All five local groups are nonempty; the product sign in each group is positive for every character being tested. Check all but one prime in each group, hence at most $23-5=18$ further primes decide local solubility for this slope.

## 4. Removing the linear factors from the local problem

Use [NegativeQuartics.md](NegativeQuartics.md) with all exceptional primes, in particular divisors of discriminants, resultants, fixed constants and the requested cutoff, included in $S$. For primitive $(x,y)$ in its prescribed congruences set
$$
 a=-(x^2+5y^2),\quad b=4y^2,\qquad F=H\cdot(K/9)\cdot G.
$$
Take $Y<x,y<2Y$ and now set $X=Y^2$. The three factors are binary quartics up to fixed scalars. None has a rational projective root. Their product is $O(X^6)$. Mark roots with the respective negative signs $(-nU/p),(nV/p),(nU/p)$ in the order $H,K/9,G$. Here the parentheses denote Legendre symbols. By the root-field calculation in that note each quartic contributes mean $1/2$ marked and $1/2$ other roots. Thus $\mu=6,\ k=l=3/2$. Use the integer sieve dimension $\kappa=2$ as an upper dimension for both DHR bounds. The local survival product still uses the actual densities.

**Remainders up to level $D$.** For the small-prime sieve exclude the origin modulo every $p$ outside $S$ together with the marked lines. Its density is $(1+(p-1)\rho_m(p))/p^2$, where $\rho_m$ counts marked projective roots. At a singled-out prime requiring a marked or other direction take the corresponding lines away from the origin. Such conditions are signed combinations of ordinary lattices. At one prime the coefficients have bounded total absolute value, since there are at most twelve directions and all pairwise intersections are the origin.

For each squarefree product $d\le D$ of conditions and each lattice in the expansion, the discrepancy in a fixed coset is $O(1+Y/\lambda)$, where $\lambda$ is the shortest nonzero lattice length. This follows by the same reduced-basis argument as in [WeightedLower.md, §3](WeightedLower.md). Every nonzero lattice vector $w$ satisfies $d\mid H(w)K(w)G(w)\ne0$. Including the DHR weights $4^{\omega(d)}$, the coefficients from the lattices and the choices of a distinguished prime costs at most $C_1^{\omega(d)}$ with absolute $C_1$. Thus for $R\ge2$ the weighted number of these lattices with a chosen shortest vector of size at most $R$ is bounded by
$$
 \sum_{0<|w|\le R}(1+C_1)^{\omega(|H(w)K(w)G(w)|)}
 \ll R^2(\log(2R))^{C_2}.                                      \tag{4}
$$
For an elementary justification, every irreducible binary form $f$ of degree $d_f$ has
$\sum_{|w|\le R,w\ne0} C^{\omega(|f(w)|)}\ll R^2(\log(2R))^{C'}$
for each fixed $C$. Outside a finite exceptional set, $p\mid f(w)$ has density at most $(d_f+1)/p$. Factor the squarefree kernel of $|f(w)|\ll R^{d_f}$ into a bounded number of blocks of product at most $R$, apart from a bounded number of primes $>R$. This is possible by greedy packing, since the product of any two consecutive closed blocks exceeds $R$. If there are at most $b$ blocks, then $C^{\omega(|f(w)|)}$ is at most a fixed constant times the sum of $C^{b\omega(e)}$ over squarefree divisors $e\le R$ of $|f(w)|$, by taking the block with most factors. Sum by divisibility modulo $e$: there are $\ll (R/e)^2 e(d_f+1)^{\omega(e)}$ choices, with a constant adjustment for exceptional primes. The Euler-product upper bound gives the asserted logarithmic loss. The same proof applies directly to the degree-twelve product. No linear direction with identically zero value occurs here.

Summing reciprocals of minima up to $\sqrt D$ dyadically using (4), then using the ordinary $O(D(\log D)^{C_3})$ bound for the total number of terms, gives aggregate error
$$O((D+Y\sqrt D)(\log X)^{C_4}).$$
Choose the fixed exponent in $D=X/(\log X)^A$ large enough. This argument also covers the remainders at a singled-out other root with level $D/p$.

**Square factors and repeated failures.** Among survivors, pairs nonprimitive at a prime $p\ge z$ cost $O(Y^2/z)$ by summing over common divisors. For a primitive pair with a marked factor repeated at $z\le p<y=X^{1/u}$, a root lifts uniquely to a projective root modulo $p^2$. Its lattice has determinant $p^2$ and minimum $\gg p^{1/2}$ since the corresponding quartic has a nonzero value divisible by $p^2$ on every nonzero lattice vector. Summing the area and boundary bounds over the bounded number of roots per prime costs
$$
 O(Y^2/z+Y\sqrt y+y)=o(XV(z))
$$
because $u>1$. Repetitions at $p\ge y$ contribute **with multiplicity** via the logarithm in (1). We never discard a possible local failure just because the valuation is even. At most $O(\log X)$ times the above power-saving counts is still negligible. Thus the size estimate is valid for marked factors with multiplicity on the retained primitive inputs. For a prime in a credit interval below $z$ only primitive directions are used.

**Upper sieve at the lower end.** To avoid ambiguity, the coordinate $y$ in $(x,y)$ is unrelated to the Richert cutoff $y_0=X^{1/u}$, denoted by $y$ in (1) and in the preceding estimates for $z\le p<y$. In the binary estimate use
$$
 \mathcal U(s)=
 \begin{cases}
     13/s^2,&0<s\le2,\\
     F_2(s),&s>2 .
 \end{cases}
$$
For $0<s\le2$ the ordinary Selberg upper sieve with divisor cutoff $R=(D/p)^{1/2}\le z$ gives the bound
$$
  (1+o(1))\Gamma(1+k)(2e^\gamma/s)^k
$$
relative to $V(z)$, with $k=3/2$. This is at most $13/s^2$ in the limit. For clarity, let $g(q)$ denote the local forbidden density, $h(q)=g(q)/(1-g(q))$, extending $h$ multiplicatively to squarefree integers, omitting the singled-out prime. Selberg's square weights give the reciprocal of $\sum_{j<R}\mu^2(j)h(j)$ for the main density. The remainder has coefficients bounded by a fixed constant to the power $\omega(d)$ and level $R^2$, already covered above. At all permanently omitted primes set $g(q)=h(q)=0$ in the full Euler products. The singled-out prime is large, and its removal changes both densities by $1+o(1)$.

Here is a justification of the asymptotic constant. By the prime sums, $C_0=\prod_q(1+h(q))(1-1/q)^k$ converges in prime order to a positive constant, and $\prod_q(1+h(q)q^{-t})\sim C_0 t^{-k}$ as $t\downarrow0$. This follows by dividing by $\zeta(1+t)^k$, using partial summation on the linear terms and absolute convergence on higher powers. The one-dimensional Karamata Tauberian theorem for the nonnegative measure supported on $\log j$ gives $\sum_{j<R}\mu^2(j)h(j)\sim C_0(\log R)^k/\Gamma(1+k)$. Mertens gives $V(z)\sim C_0^{-1}(e^{-\gamma}/\log z)^k$. Here $R\ge X^{c}$ for a fixed $c>0$ on the relevant interval. The numerical inequality follows from $\Gamma(5/2)=3\sqrt\pi/4$, $e^\gamma<1.782$ and $\pi<22/7$. For $s\le2$, $F_2(s)=2(2e^\gamma)^2/s^2>13/s^2$, so taking the minimum in the check does not further improve the stated constant.

The first row of the table below gives **at most seven marked factors with multiplicity**. The three Jacobi symbols in [the local calculation](NegativeQuartics.md) are positive. Hence the number of marked factors counted with multiplicity is even separately on each quartic. In particular the total is at most six. Each failed prime is marked, including any failure at even positive valuation. Therefore at most six distinct finite places fail. The retained primitive positive pairs give infinitely many different slopes because $x/y>0$ determines $a/b$ injectively in this range.

## 5. Numerical enclosures

Use [the authors' DHR parameter table](https://arxiv.org/src/1511.00601v3/anc/dhr.html), which specifies truncation downwards at twenty decimal places. The code [dhr_bounds.py](dhr_bounds.py) uses only integer and rational arithmetic and encloses each cutoff using these endpoints. Its upper bounds in (2), rounded up at seven decimal places, are

| $\kappa$ | $\mu$ | $k$ | $l$ | $v$ | $w$ | $\mathcal R$ at most | Integer bound $r$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 1.5 | 1.5 | 13 | 0.37 | 7.9416344 | 7 |
| 3 | 8 | 2.75 | 2.25 | 18.6 | 1.97 | 12.9990563 | 12 |
| 4 | 9 | 4 | 2 | 21.6 | 3.61 | 17.8757418 | 17 |
| 5 | 9 | 5 | 1 | 23.7 | 5.38 | 21.6006449 | 21 |
| 6 | 9 | 5.5 | 0.5 | 26.5 | 6.96 | 23.9220794 | 23 |

Here are the error controls to reproduce the check. Write $h=1/D_0$ for the grid width, distinct from the sieve level. Use $D_0=50000$ in dimensions three and six and $10000$ otherwise. Take $s_0=(\lfloor\beta_\kappa D_0\rfloor+2)h$ and $s_1=v-h$. The upper integral uses left endpoints for the decreasing upper function **on each side of the breakpoint 2** and right endpoints for the increasing nonnegative weight. The lower integral uses left endpoints of the increasing function $f_\kappa$. At the breakpoint the first interval ending at 2 uses the Selberg estimate and the one beginning at 2 uses the DHR estimate.

The initial $\sigma$ is $t^\kappa/((2e^\gamma)^\kappa\kappa!)$ up to 2. Bound $\gamma$ by subtracting from $H_{512}-\log512$ a quantity between $1/(2\cdot513)$ and $1/(2\cdot512)$, obtained by comparing the sum and integral of $1/t$. The $\log512$ cancels on exponentiation. The positive exponential series is bounded by a partial sum and a geometric majorant of its tail. For later grid cells integrate
$$
 d(\sigma(t)/t^\kappa)=-\kappa\,t^{-\kappa-1}\sigma(t-2)\,dt
$$
using monotonicity of $\sigma$ to bound the delayed factor by its endpoint enclosures. Monotonicity follows from the initial formula and $\sigma'(t)=\kappa(\sigma(t)-\sigma(t-2))/t$. Before $\alpha_\kappa$ use $F_\kappa=1/\sigma$, and before $\beta_\kappa$ use $f_\kappa=0$. Thereafter integrate the two delay equations (8) of Booker–Browning, bounding the delayed functions by monotone endpoints with the powers of $t$ integrated exactly. In the cell crossing $\beta_\kappa$ use zero as the lower bound and integrate over the full cell for an upper bound. Across $\alpha_\kappa$ use monotonicity of $F_\kappa$ and nondecrease of $t^\kappa F_\kappa(t)$, which holds on the initial piece as well. Every arithmetic operation on grid enclosures rounds outwards in units of $10^{-42}$. Neither a floating-point optimization nor an assumed exact optimum is used.

The four one-variable conclusions share the same prescribed progression, but their sieves may select different values of the free variable. The last step for the original problem would need a **single** slope giving both an everywhere locally soluble target and a sufficiently small Selmer group, or a different argument for the existence of a rational point.

## 6. Why tuning this weight cannot lower six to four

For the binary problem put $a_0=v-w>1$. Since $\mathcal U\ge1$, $f(v)\le1$ and $0\le f(t)\le f(v)$ for $t\le v$, the threshold (2) is bounded below by
$$
 6\frac v{a_0}+\frac32\left(\log a_0-1+\frac1{a_0}\right)
   -\frac32\frac{v-\beta_2}{a_0}
 \ \ge\ 3+\frac32\left(\log a_0+\frac{\beta_2+1}{a_0}\right).
$$
The expression on the right is minimized at $a_0=\beta_2+1$. Its minimum is $9/2+(3/2)\log(\beta_2+1)>6$. Thus this same bound, even with the entire available credit interval, cannot prove a marked count of at most five, which would round down to four by parity. This limitation is on the weight argument. It is not a lower bound on the true number of failed primes.
