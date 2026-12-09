# Enlarging the row primes and extracting disjoint supports

This is a corollary of [WeightedRankSieve.md](WeightedRankSieve.md), with an explicit remaining lower-bound hypothesis. It concerns the prime-twist strategy only.

## 1. Adjusting the row intervals

Fix any constant $D>30$, for example $10{,}000$. Keep $L=\log\log X$ and $m=2\lceil30L\rceil$, and now choose
$$
 Y=(\log X)^{D+1}.
$$
Each row set has $m/2$ primes in $[Y,2Y]$ and $m/2$ in $[Y^3,2Y^3]$. The congruence $R\equiv1\bmod M_0$ is unchanged. The proof of (1) applies without any change of exponents: $\log M=O_D(L^2)$, $\log Y\asymp_D L$ and the two cutoffs $\exp(L^3),X^2\exp(-L^4)$ still have the required separation. In (5), for dyadic scale $U_1\le Y^{3/2}$ the exceptional fraction is $O_D(L/U_1)$ and for larger $U_1$ it is $O_D(L/\sqrt Y)$, just as before.

If all nonfixed prime factors of the three column groups already exceed $(\log X)^D$, one can omit Siegel–Walfisz from that proof. In this case we only need (4) for $d>(\log X)^D$. At the first scales the exceptional weighted harmonic bound in each interval is $O_D(L^{C}(\log X)^{-D/2})$. At the other scales it is $O_D(L^{C}(\log X)^{-(D+1)/4})$. The contribution from the nonexceptional part is $O(L^{24}(3/4)^{m/2})$. Thus all these terms are smaller than every fixed inverse power of $L$ in expectation. In particular only a proportion $o(1)$ of the choices of the row sets must be discarded.

### Extra rows for the three small square classes

One may also include three further distinct primes $T_1,T_2,T_3$ in $[Y,2Y]$, outside the regular row sets, with residues $23,13,17$ modulo 24 respectively. Require $v_{T_i}(a)=1$ and $T_i\nmid b$. They act as additional tests with nonsquare bits
$$
 ([{-1}]_{T_i},[2]_{T_i},[3]_{T_i})=(1,0,0),\ (0,1,0),\ (0,0,1)
$$
respectively, by quadratic reciprocity. They are **not** included among the $m$ ordinary rows for either matrix, so the identities for the group sums there remain unchanged. Include their powers $T_i^{e_i}$, $e_i\in\{1,2\}$, in $M$ when fixing cosets. All three quadratics and $PN$ are units at these primes. They change $\log M$ by $O_D(L)$ and introduce no new term in the small-product test (4) of the rank sieve. The estimates for uniform local means and lattice errors apply with this enlarged $M$. When extracting disjoint supports, choose fresh such primes at each step, which is possible by the prime number theorem in these fixed progressions and the same bound on the size of the forbidden set. Their presence changes the upper bound on the nonfixed support from $180L+4$ to $180L+7$. The optional increase by three has no effect on the density limit below.

## 2. A bound for the size of the support

Put $\mathscr F=abPNHKG$. Remove all primes of $M$ from $\mathscr F$ and write $u$ for the resulting positive integer. As in §2 of the rank sieve, in each permitted coset one has
$$
 \sum_{(a,b)}2^{\omega(u)}\ll V(\log X)^{10},\qquad V=X^2/M^2. \tag{1}
$$
For this estimate the sum may include nonprimitive pairs. Indeed the same [Chan–Koymans–Pagano–Sofos Theorem 1.9](https://research-explorer.ista.ac.at/download/19363/20889/2025_JourNumberTheory_Chan.pdf#page=5) applies to $u$ on the initial coset, with the fixed multiplicative function $2^{\omega(\cdot)}$. At $p\nmid M$ the degree-ten homogeneous polynomial has at most ten projective roots. These are distinct geometric roots outside 2 and 3, by the displayed formulas for the linear and quadratic factors. The local density at $p$ is at most $10/p+O(p^{-2})$ and at $p^2$ is $O(p^{-2})$, separating the origin and the smooth roots. Uniform geometric decay at higher powers follows by assigning at least a tenth of the total valuation to one geometric linear factor after an unramified splitting extension, or by the degree-one and degree-two bounds for the individual rational factors. Primes dividing $M$ have zero density after removal. Thus the first-order logarithm of the Euler bound is at most $10/p+O(p^{-2})$, giving (1).

By (2) of the rank sieve and Cauchy–Schwarz the weight of the primitive pairs with $\omega(u)>60L$ is
$$
 \ll V(\log X)^{(12+10-60\log 2)/2}\ll V(\log X)^{-9}.
$$
Hence the total nonfixed support, including the two row sets, may be restricted to at most $60L+2m\le180L+4$ distinct primes. This restriction costs less than every fixed inverse power of $L$ on the $V$ scale.

## 3. Excluding supports of previously chosen slopes

Fix a set $\mathcal S$ of primes greater than $(\log X)^D$, disjoint from the prime divisors of $M$. For each $q\in\mathcal S$, a primitive pair with $q\mid\mathscr F$ lies on one of at most ten lines in $\mathbb P^1(\mathbb F_q)$. For a finite slope, fixing $b$ in the coset leaves $O(X/(Mq)+1)$ choices for $a$, and one reverses the variables at infinity. Consequently the number of such pairs before weighting, for **any** prime of $\mathcal S$, is
$$
 \ll V\sum_{q\in\mathcal S}\left(\frac1q+\frac1{\sqrt V}\right).
$$
Apply Cauchy–Schwarz once to the entire union and use the square moment (2) of the rank sieve. If $|\mathcal S|\le(\log X)^{D/2+1}$, the excluded weight is at most
$$
 \ll V(\log X)^6
 \left(|\mathcal S|((\log X)^{-D}+V^{-1/2})\right)^{1/2}
 \ll V(\log X)^{6.5-D/4}.                                    \tag{2}
$$
The right side is negligible compared with $V L^{-B}$ for every fixed $B$. This calculation is uniform even for primes larger than $X$. Both bounds in §§2–3 may be summed over any collection of permitted cosets, replacing $V$ by the sum of their volumes.

## 4. The exact lower bound sufficient for extraction

Suppose that for some fixed $B$, a proportion bounded away from zero of the ordered choices of the two disjoint row sets have the following property. On any prescribed collection of permitted cosets for each such choice, there is a subset of primitive slopes satisfying the desired fixed local conditions, with **all prime factors of $\mathscr F$ outside $M_0$ larger than $(\log X)^D$**, and with total weight at least
$$
 c\,L^{-B}\sum_{\text{cosets}}V
$$
for a fixed $c>0$. The congruences at $M_0$ must refer to a fixed set of primes; all other row primes vary in the prescribed intervals. This hypothesis is also sufficient if the valuations at the rows are required to be exactly one, using the coset count in §6 of the rank sieve.

Then one can extract $\lfloor(\log X)^{D/2}\rfloor$ slopes in this box with pairwise disjoint supports outside $M_0$, each having at most $180L+4$ nonfixed primes and both matrices of maximal rank. To prove this, let $\mathcal S$ consist of the nonfixed support of the previously selected slopes. Its size is less than $(\log X)^{D/2+1}$ for large $X$. A random choice of the rows meets $\mathcal S$ with probability
$$
 \ll_{M_0,D} m |\mathcal S|\log Y/Y=o(1).
$$
The rank sieve holds for a proportion $1-o(1)$ of row sets. We can therefore choose a row set satisfying the lower bound and rank-sieve estimate, disjoint from $\mathcal S$. The rank failures, the excessive-support tail, and the old-support exclusions (2) together have smaller weight than the assumed lower bound. This gives the next slope and proves the induction.

For a later use of this extraction, if each slope admits at least one successful assignment of the nonfixed twist symbols conditional on the **same** fixed symbols, the CRT and primes in arithmetic progressions give a relative missed density at most
$$
 \left(1-2^{-180L-4}\right)^{\lfloor(\log X)^{D/2}\rfloor}
$$
inside that fixed symbol class. This tends to zero when $D>360\log 2$, in particular at $D=10{,}000$. The limit in the twisting prime is taken first for each fixed $X$, so no uniform prime-counting theorem in the final product of all supports is required. This last observation presupposes the separate local and Selmer argument supplying one successful assignment per slope.
