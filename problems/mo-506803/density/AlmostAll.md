# A density-one argument for the Nakao quartic

**Status.** Research manuscript for independent scrutiny. This is an asymptotic assertion. It does not prove the original assertion for every coefficient. The analytic and descent arguments here have not been formalized in Lean.

For $n>0$ put $X_n:x^4+y^4+z^4=2n^2d^4$. We call $n$ admissible if it is squarefree and coprime to $290$. The required points have $d\ne0$. Existence of such an integral point and existence of a rational projective point are equivalent.

**Claim.** Apart from $o(N)$ integers, each admissible $n\le N$ admits a slope for which the associated two-covering is everywhere locally soluble and its Jacobian has full rational 2-torsion and $2$-Selmer dimension three. Consequently, using [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), the relative natural density of soluble coefficients in the admissible integers is one. That corollary invokes the recent low-corank BSD preprint. We use the stated theorem as an external input and do not independently certify its analytic proof.

The argument uses an auxiliary height $Y$ far below the size of the largest prime divisor of $n$. We select a family of slopes for the smaller factors, then leave the largest prime free until the last count. All losses below are for **integers**, with no estimate for the distribution of primes in large progressions at this last stage.

## 1. Parameters, a gap, and the largest prime

Write $\lambda=\log\log N$ and take $L=\log\log Y$ between $0.09\lambda$ and $0.11\lambda$. Except for $o(N)$ integers we may assume
$$
 \sqrt N<n\le N,\qquad \omega(n)\le2\lambda,\qquad
 p_*:=P^+(n)\ge N^{1/(4\lambda)}.
$$
Indeed $\sum_{n\le N}2^{\omega(n)}\ll N\log N$, and the last inequality then follows by squarefreeness. Use $n=p_*d$.

We can also ask for a scale with
$$
                \text{no prime factor of } n \text{ in } (Y^{1/5},Y^{10}].           \tag{1}
$$
Here and below statements at a single scale are uniform in the indicated range, or may be used at any fixed finite number of scales. Given $J$, choose $J$ scales with $L=0.09\lambda+5j$, $1\le j\le J$, for large enough $N$. Their bands are disjoint. At each scale the reciprocal-prime sum in the band tends to $\log 50$, and every prime in any band is $N^{o(1)}$ with minimum tending to infinity. For any fixed subcollection of $t$ bands the proportion of integers avoiding their union tends to $50^{-t}$. To see this, apply the two Bonferroni bounds to divisibility by primes in that union. At each fixed order $k$ the floor errors divided by $N$ are $N^{-1+o(1)}$, and the elementary symmetric sum tends to $(t\log50)^k/k!$. Now let the truncation order tend to infinity. By finite inclusion-exclusion the proportion without any gap tends to $(1-1/50)^J$. It suffices to show the bad count for one scale **with** (1) is $o(N)$, then take $J$ arbitrarily large.

At the chosen scale put
$$
 L=\log\log Y,\quad z=(\log Y)^{10000},\quad W_*=\exp(L^4),\quad m=2\lceil100L\rceil.
$$
All inequalities between these scales are asymptotic. In particular $z<W_*<Y^{1/5}$ eventually. Sort the primes of $d$ into small ($\le W_*$), medium ($W_*<p\le Y^{1/5}$), and large ($p>Y^{10}$). Write $d_s$ for the product of its small primes greater than 7. Let $C_s=7d_s$. We include 7 once regardless of whether $7\mid n$. Then $\log C_s=O(L^5)$. The support of $d_s$ and the decision on $3,7$ are independent of $p_*$ for every integer under consideration, because $p_*>Y^{10}$.

## 2. Initialization at small primes

Use $4Y<a<5Y,\ Y<b<6Y/5$ and write
$$
 P=a+b,\quad M=a-b,\quad H=M^2-2b^2,\quad K=M^2+2b^2,\quad G=P^2+2a^2,\quad g=G/9,\quad
 U=aP,\quad V=bM .
$$
Put $\mathscr F=abPMHKG$. Fix $a\equiv5\bmod256$, $a\equiv1\bmod27$, $b\equiv128\bmod256$, $b\equiv3\bmod27$. Also take $a\equiv1\bmod49$ and $b\equiv7\bmod49$. At every prime $p\mid d_s$ require
$$
 b\ne0,\qquad a\equiv k_p b\pmod p,\qquad
 p\nmid\mathscr F,\qquad (-GH/p)=(KH/p)=1.                    \tag{2}
$$
The first inequality here is modulo $p$. Fix just one such $k_p$ by the character sum and the finite list in [the residue calculation](../conditional/SchinzelFibres.md). We do not impose any simultaneous primality assumption. In particular $P$ is still free to take any nonzero residue modulo $p$.

Choose disjoint row sets $\mathcal R_a,\mathcal R_b$, each of $m$ primes congruent to 1 modulo $256\cdot27$, half in $[Z,2Z]$ and half in $[Z^3,2Z^3]$, where $Z=(\log Y)^{10001}$. Add three primes in $[Z,2Z]$ of respective residues $23,13,17\bmod24$ as supplementary $a$-rows, and a further $b$-row of residue $17\bmod24$. Use independent uniform samples in the indicated progressions without replacement. The supplementary rows are not in the two matrices. Discard a choice if any row prime divides $C_s$; its probability is $o(1)$ by the prime number theorem in fixed progressions. Prescribe exact valuation one of $a$ at each $a$-row, including the supplementary ones, with $b$ a unit. Interchange the roles at the $b$-rows. Take all four supplementary rows distinct and outside both ordinary groups. Put $M_0=256\cdot27$ and let $Q$ be the product of all rows, $\log Q=O(L^2)$. No growth of the modulus **defining the row primes** is used.

Weight by $w=r(P)r(M)r(H)$, $r=1*\chi_{-4}$. There is a family of slopes with
$$
 \begin{gathered}
  ab'PMHKg\text{ squarefree and prime to }42,\quad b'=b/(128\cdot3\cdot7),\\
  \text{no prime outside }2,3,7\text{ dividing }\mathscr F\text{ is at most } z,\\
  \sum w\gg \mathcal V L^{-C},\qquad
  \mathcal V\asymp \frac{Y^2}{Qd_s}\prod_{p\mid d_s}(1-1/p) .
 \end{gathered}                                                    \tag{3}
$$
Here $\mathcal V$ denotes the volume scale before sieving, with the constant initial congruences and the factors $(1-1/R)^2$ at the rows understood. Retain only positive weights, so all primes of $PMH$ are 1 modulo 4. The letter $C$ in estimates denotes an absolute constant which may increase from occurrence to occurrence.

Here are the details of the uniform extension of [the weighted lower bound](WeightedLower.md) giving (3). The changes below are made **at each occurrence**, before applying the estimates of that proof.

* Use $Y$ for its scale, let the middle-divisor cutoff be $Y^{1/2}\exp(-L^8)$, and use $\exp(L^7)$ as the upper transition in the square-factor tail. The combined modulus for one term of the lower sieve is at most $\exp(O(L^5))$. This follows from $\log C_s=O(L^5)$ and the other factors being $\exp(O(L^2))$. The lattice and truncation errors from §§3–4 still save more than any fixed inverse power of $L$ relative to $\mathcal V$. In the divisor switch, an interval of logarithmic width $O(L^8)$ still costs only a fixed power of $L$.
* Remove $7$ and the primes of $d_s$ from the small sieve. At all these primes $P,M,H$ are units. At each prime of $d_s$ the required primitive line has density $(1-1/p)/p$. At 7 use the fixed congruences. The changes in the product of the local constants are at most a fixed power of $L$ in either direction, since $\sum_{p\mid C_s}1/p=O(\log L)$. The restrictions at $2,3,7$ also keep the primitivity check valid.
* For fixed $P$ in the middle term, take the modulus $Qd_s$ in [the fixed-sum upper bound](FixedPMean.md). At each $p\mid d_s$ there is exactly one allowed value of $M$ modulo $p$, namely $(k_p-1)P/(k_p+1)$, with $p\nmid P$. All factors of $\mathscr F$ are units on this class. Consequently the auxiliary sequence of that proof always has valuation zero there, even if $p\le z$. Thus $\beta(p^j)=0$ there for every $j\ge1$, precisely as at the original modulus primes. Removing this finite list of Euler factors costs at most $L^{O(1)}$. One can drop the mod 49 restriction in this upper bound at constant cost. The resulting factor $Y/(Qd_s)$ is on the required scale, including the harmless factor $\prod_{p\mid d_s}(1-1/p)^{-1}\ll L^{O(1)}$.
* For the square-factor tail, test $p^2\mid\mathscr F$ only away from $2,3,7$ and the rows. The rows have their exact valuations, 7 is removed from $b$, and (2) already handles the small fixed primes of $d_s$. The previous estimates apply since the enlarged transition $\exp(L^7)$ exceeds every fixed power of the initial modulus.

For the upper bounds, write $M_{\rm tot}=M_0\cdot49\cdot d_s Q^2$. Use the permitted full residue classes modulo $M_{\rm tot}$ and sum their bounds. The constants in the divisor estimates remain uniform. The counts of full residue classes times $Y^2/M_{\rm tot}^2$ equal the scale $\mathcal V$ with the exact local factors. The second moment of the weight on primitive pairs is $\ll \mathcal V(\log Y)^{12}$ by [the rank sieve, §2](WeightedRankSieve.md). Exceptional primes of $M_{\rm tot}$ have zero density for divisibility of $PMH$, and removing factors at any of them is harmless in this upper bound (using the upper bound $12/p$ for the first-order term). Likewise [the support-size estimate](DisjointSupports.md) gives
$$
                  \sum w^2\ll\mathcal V(\log Y)^{12},\qquad
 \sum_{\omega(\mathscr F^\circ)>60L}w\ll\mathcal V(\log Y)^{-9},        \tag{4}
$$
where the circle removes all primes of $M_{\rm tot}$. In the second estimate apply the multiplicative upper bound to $2^{\omega(\mathscr F^\circ)}$ on the original cosets, then Cauchy–Schwarz. All estimates for (3)–(4) are before any screening at medium or large prime factors.

## 3. Appending the small-prime columns

For ordinary rows $R\in\mathcal R_a$ form the matrix of nonsquare bits $[s]_R$ with columns indexed by all primes of $H,g,C_s$. For $\mathcal R_b$ use $H,K,C_s$. The quadratic groups have the two indicator relations of [the weighted rank sieve](WeightedRankSieve.md). The extra primes of $C_s$ are **individual columns**, without an indicator relation. In particular we do not demand that the row primes be 1 modulo those primes.

We show that for all but $o(N)$ choices of $n$ a proportion $1-o(1)$ of row choices allow both matrices to have no additional kernel relation, after deleting a subset of slopes of weight $o(\mathcal V L^{-C})$. The letter $C$ here is the fixed exponent from (3). We can demand any fixed inverse power of $L$ for this deletion. The exceptional mass statement is with respect to the counting measure on integers, and independent of restrictions at the medium and large prime factors.

Here is the extension argument in detail. In [the rank sieve](WeightedRankSieve.md) use $X=Y$ (our height), use $Z=(\log Y)^{10001}$ in its two row intervals, and increase the row count to $2\lceil100L\rceil$. Use the cutoffs $\exp(L^7)$ and $Y^2\exp(-L^8)$ instead of $\exp(L^3)$ and $X^2\exp(-L^4)$. In its §2 the fixed-coset modulus is now $M_{\rm tot}=\exp(O(L^5))$. The area, boundary, and short-vector estimates used there are unchanged up to $Y^{o(1)}$. In the exceptional Euler bounds, $\sum_{p\mid M_{\rm tot}}1/p\ll\log L$ still holds. For the row sampling in §3 the constant defining the progression is **only** $M_0$.

Complement the quadratic subsets as in that proof. Write $h,t$ for their products, with $h\le\sqrt H,\ t\le\sqrt{J'}$, $J'=g$ or $K$, and $c\mid C_s$ for the selected extra columns. Then $d'=ht$ is coprime to $c$, and the additional relation requires
$$
             cd'>1,\qquad (cd'/R)=1\quad\text{for every ordinary row of this matrix}.       \tag{5}
$$
Using $g=G/9$ rather than $G$ merely strips a fixed prime. The complement bound for $g$ is just as strong.

**Small disclosed product.** For $d'\le\exp(L^7)$ the bound (3) of the rank sieve, summed over allocations and roots, costs at most
$$
 C_1\mathcal V L^{C_2}
 \sum_{c\mid C_s}\ \sum_{\substack{d'\le \exp(L^7),\ (d',c)=1\\ d'\ {\rm squarefree},\ (5)}}
               \frac{8^{\omega(d')}}{d'}.                                \tag{6}
$$
Only products prime to 6 are included. If $d'=1$ the weight estimate for $h=t=1$ applies. The bound is on the fraction after dividing out $\mathcal V$, even though $\mathcal V$ depends on $n$ and the row choices.

Average the double sum over integers $n\le N$ and independent random choices of the ordinary row primes. We may extend the sum to all $c\le\exp(O(L^5))$ squarefree and prime to 6. The probability of $c\mid 7d_s$ is at most $7/c$. If a row divides $c$ the event is ignored, and discarded row choices have already been accounted for. Grouping by $u=cd'$ bounds the mean by
$$
 7\sum_{\substack{1<u\le\exp(2L^7)\\u\ {\rm squarefree},\ (u,6)=1}}
      \frac{9^{\omega(u)}}{u}\Pr\big((u/R)=1\text{ at all rows in the group}\big).
$$
This is $\ll_A L^{-A}$ for every fixed $A$. Indeed §3 of the rank sieve proves the assertion in expectation before Markov's inequality. Increasing 8 to 9 replaces $64^{\omega}$ by $81^{\omega}$ in the Cauchy–Schwarz bound. The number of dyadic intervals is $O(L^7)$; every such loss is a fixed power of $L$. Take the small-modulus Siegel–Walfisz threshold $L^B$ with $B$ sufficiently large in terms of $A$. The two large-sieve estimates in that section have the same switch at $Z^{3/2}$ and give an arbitrary inverse power of $L$ above the threshold. The nonexceptional probability $(3/4)^{m/2}$ beats any fixed power of $L$. Applying Markov in the two variables proves the assertion for (6). No uniform primality theorem for an arithmetic progression of modulus $C_s$ was used.

**Intermediate range.** For each fixed $c$ the row condition now permits one prescribed symbol at each row instead of all plus signs. This has the same number of reduced residue classes, so the Shiu bound in §4 applies unchanged. The main term there, before weighting, is $\ll\mathcal V\,2^{\omega(C_s)-m}(\log Y)^4$ after summing over $c$. For the divisor count use $\omega(C_s)\le 1+2\lambda\le 1+23L$. Thus the saving is more than $(\log Y)^{-100}$. The shortest-vector discrepancy summed up to $Y^2\exp(-L^8)$ absorbs the additional factor $2^{1+2\lambda}$ and all powers of $M_{\rm tot}$. Use (4) and Cauchy–Schwarz to recover the claimed weighted bound.

**Balanced range.** If $d'>Y^2\exp(-L^8)$ then $h$ and its complementary product from $H$ lie between $Y\exp(-2L^8)$ and $Y\exp(2L^8)$. This event is counted only once, independently of $c$. The argument of §5 of the rank sieve is unchanged: the number of dyadic bands is still polynomial in $L$, and the displayed power savings in $\log Y$ there dominate that cost. This completes the extended rank estimate.

In particular, for a typical small-prime initialization at least half the row choices are good, each with an initial weight after all exclusions in (3)–(5) of $\gg\mathcal V L^{-C}$. Fix the ensemble for each such $d_s$ by taking the uniform measure on good row choices and, within a row choice, the remaining weights normalized to total mass one. This rule uses no knowledge of $p_*$ or the primes above $W_*$.


## 4. Filtering at the remaining factors of $d$

When we add a prime $\ell\mid d$ with $\ell>W_*$ we require
$$
 \ell\nmid\mathscr F,\qquad (-GH/\ell)=(KH/\ell)=1.                     \tag{7}
$$
Append the column $([\ell]_R)_R$ to each of the two ordinary row matrices, requiring that it be independent modulo all previous columns of that matrix. The weight is a probability on pairs (row choice, slope). Keep only successes and renormalize. Process the primes in increasing order. We prove that for all but $o(N)$ integers satisfying (1), at every step at least $1/16$ of the current mass survives. In particular the distribution used for a trial prime depends on the preceding primes only.

Let $w_0(a,b)$ denote the marginal weights on slopes in any of the good row groups after normalization. From (3), (4) and $\mathcal V=Y^{2-o(1)}$, we have $\sum w_0^2\le Y^{-2+o(1)}$. By convexity the same bound holds on mixing the rows. Any previous successes together increase each weight by a factor at most $16^{2\lambda}$, so the current marginal weights $w_1$ still satisfy
$$\sum w_1=1,\qquad \sum w_1^2\le Y^{-2+o(1)}.$$

Consider a dyadic block $T<\ell\le2T$ intersected with either the medium range or the large range. The following estimates apply to **any** previous distribution satisfying the stated bounds.

**The column tests.** On a given row choice and slope, there are at most $60L+\omega(C_s)+\omega(d)\le60L+1+4\lambda$ existing columns, including the quadratic primes. Each group has $m\ge200L$ rows. Over integers modulo the product of the row primes, unit inputs give uniform independent bits. The probability of lying in the span is at most $2^{60L+1+4\lambda-m}$. For an interval of length $T$ add $O(\exp(O(L^2))/T)$; our trial primes exceed the row primes and $T\ge W_*/2$. We count only inputs prime to all the rows when applying the bound. For the two groups together the exceptional count is $\ll T\exp(-5\lambda)$, since $(140\cdot0.09-4)\log2>5.96$ and $L\ge0.09\lambda$. Average over the current distribution and apply Markov. Apart from $O(T\exp(-5\lambda))$ primes, both column tests together lose at most $1/16$ of the mass. This uses no union bound over the many possible row choices.

**Medium primes.** The function in (7) on $\mathbb F_\ell^2$ has mean $1/4+O(\ell^{-1/2})$, by the three quartic character sums of [the residue calculation](../conditional/SchinzelFibres.md). By [the adaptive moment estimate](MediumPrimes.md) the number of primes in the block for which (7) retains less than $1/8$ of the mass is $\ll k\exp(B/k)$, where $B=o(\log Y)$ and $k=\lfloor\log Y/(4\log(2T))\rfloor$. This is $\ll(\log Y)T^{o(1)}\ll T\exp(-5\lambda)$ since $T\ge\exp(L^4)/2$. One may bound the last block by extending the moment summation up to twice $Y^{1/5}$, where $k$ is still positive.

**Large primes.** For $\ell>Y^{10}$ none divides $\mathscr F$, since each separate factor is $O(Y^2)$. Expanding the indicator in (7) gives $1/4$ times one plus the three quadratic characters associated to $HK,-Hg,-Kg$; the factor 9 has been removed. For each of these three maps, its value is a signed squarefree integer of absolute value $O(Y^4)$. The multiplicity of a given value is $Y^{o(1)}$: the two factors can be recovered in at most a divisor bound many ways, then they determine the pair $(a,b)$ up to bounded multiplicity. For $H,K$ solve for $b^2$ and $(a-b)^2$; for $H,G$ solve for $a^2$ and $b$; for $K,G$ use $K=U-3V,G=3U-V$ to recover $U,V$ and then the slope and scale. All quadratic groups are nonempty.

Group the marginal weights by the resulting primitive quadratic character, with conductor at most four times the absolute value. The sum of squares of grouped weights is at most $Y^{-2+o(1)}$ by the multiplicity bound. The dual classical multiplicative large sieve, as in [the rank sieve](WeightedRankSieve.md), bounds the sum of squares over the block for each such weighted average of characters by
$$
  O\big((T+Y^8)Y^{-2+o(1)}\big).
$$
The sum over primes is bounded by the sum over integers. Thus there are $\ll T\exp(-5\lambda)$ bad primes here as well, since $T\ge Y^{10}/2$.

**Accounting for adaptivity.** At a first failure let $d'=n/\ell$. The largest prime of $d'$ is $p_*$, since $\ell$ was a different factor. The previous small-prime initialization is determined by $d'$. In the block at most $2\lambda+1$ distributions can be relevant for this $d'$, according to the position among its other factors. Each is determined before inserting the trial prime. There are at most $N/T$ choices of $d'$. Summing the preceding bounds over $O(\log N)$ blocks and these possible positions costs $O(N(1+\lambda)e^{-5\lambda}\log N)=o(N)$. This justifies the induction. The bounds also hold if both endpoints of a dyadic block are further restricted.

## 5. Extracting disjoint supports after the adaptive steps

Write $\mathcal S(a,b)$ for the primes of $\mathscr F$ outside $2,3,7$. They exceed $z$ and number at most $s=460L+8$ by (4), including the ordinary and the supplementary rows. They are disjoint from the primes of $d$. On the initial mixture, the probability that a given prime $q>z$ is one of the prescribed rows is $O(L\log Z/Z)$ because at least half the choices have been retained. If it is not a row and does not divide the initial modulus, the count on each coset of the initial lattice with $q\mid\mathscr F$ and the pair primitive is
$$
 \ll V_{\rm cell}(1/q+V_{\rm cell}^{-1/2}),\qquad V_{\rm cell}=Y^2/M_{\rm tot}^2.
$$
This follows by fixing one coordinate and using at most ten projective roots as in [the extraction note](DisjointSupports.md). Any further $q>z$ in the fixed support is excluded by (2). Summing cosets, using Cauchy–Schwarz and (4), and dividing by the lower bound for the retained weight gives a bound
$$
 O\left(L^{C_3}(\log Y)^6\left(z^{-1/2}+Y^{-1/2+o(1)}\right)\right)
$$
for the non-row probability. Conditioning on the subsequent successes increases this and the row probability by a factor at most $16^{2\lambda}\le\exp(62L)$. Thus each $q>z$ belongs to the final support with probability at most $\exp(-4900L)$ for large $N$.

It follows by greedy selection that we can take $m_*=\lfloor \exp(1000L)\rfloor$ slopes with pairwise disjoint supports outside $2,3,7$. Indeed, before each choice, the probability of meeting any support already used is at most $m_*s\exp(-4900L)<1$. Save one associated row choice with each slope. This selection can be made solely from $d$ and the scale.


## 6. Choosing the largest prime last

For each fixed $d$, enumerate the unit residues of $p_*$ modulo $168$ and its possible Legendre symbols at the primes of $d$ outside $2,3,7$. There are at most $168\cdot2^{2\lambda}$ such patterns. These data and reciprocity fix all the cross-symbols that enter the local calculations. There is no assertion of statistical independence between the pattern and other residues.

Fix one pattern. Each slope from §5 admits a successful assignment of the bits $[p_*]_q$ for $q\in\mathcal S(a,b)$ by [the adaptive twist lemma](AdaptiveTwist.md). Its hypotheses are exactly (2), (7), the augmented matrix kernel assertion and the row and sign conditions above. In these assignments the local target is the covering class after multiplication by one rational two-torsion image. Restoring that image does not affect membership in the Selmer group. The conclusion is valid for every largest prime fitting the pattern and the assignment. The lemma is an existence assertion about the bits. One does not need to exhibit a prime realizing all assignments at once.

For the counting argument set $T=N/d\ge N^{1/(4\lambda)}$. Count **all** positive integers up to $T$ that miss the selected bit assignments at every one of the $m_*$ slopes. The pattern is held fixed in selecting the assignments, but is not imposed on the counted integers. For a slope an integer is a hit when it is a unit at every support prime and has all the required bits. On complete residue systems the success probability is
$$
  u_j=2^{-|\mathcal S_j|}\prod_{q\in\mathcal S_j}(1-1/q)\ \ge\ 2^{-s-1}.
$$
The events are pairwise independent on complete residue systems, by the disjoint supports. Each modulus is $\ll Y^{10}$ since it divides $|\mathscr F|$. Summation up to $T$ changes the expectation of any one indicator or any product of two by $O(Y^{20}/T)$. Writing $H_*$ for the number of hits and $\mu=\sum_j u_j$, this gives
$$
 \mathbb E(H_*-\mu)^2\le \mu+O(m_*^2Y^{20}/T).
$$
Consequently the fraction missing every assignment is
$$
                 O(2^s/m_*+2^{2s}Y^{20}/T).
$$
In the first term $2^s/m_*\ll\exp(-(1000-460\log2)L)$, which is $O(e^{-60\lambda})$. The second is smaller since $\log T\ge e^\lambda/(4\lambda)$ and $\log Y\le e^{0.11\lambda}$. A failing actual prime must miss the assignments for its own pattern. Summing the integer bound over the patterns and all $d$ therefore costs
$$
             \ll 2^{2\lambda} e^{-60\lambda}\sum_{d\le N}\frac Nd=o(N).
$$
This last count is the reason that many disjoint supports were needed. It avoids a uniform prime-number theorem for the product of the support moduli.

## 7. Conclusion and limits

Take first the limit in $N$ at each fixed number of gap scales, then let their number tend to infinity as in §1. The failure set among admissible $n$ has size $o(N)$. The admissible integers have positive natural density, by the ordinary squarefree sieve with the fixed exclusions at $2,5,29$. Hence the relative density of coefficients with a successful Selmer certificate is one. The [two-covering reconstruction](../selmer/README.md) and the cited low-corank input give the soluble-coefficient conclusion.

This argument supplies no uniform upper bound on the largest exceptional coefficient and cannot exclude an infinite set of exceptions of density zero. In particular the passage from a density-one conclusion to **every** prescribed $n$ is missing. No simultaneous-prime conjecture was used in this argument. The separate [pointwise conditional route](../conditional/SelmerDescent.md) retains such a hypothesis.
