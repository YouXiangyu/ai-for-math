# A weighted rank sieve for the two quadratic-factor matrices

This note proves an **upper bound for rank failures**, not a lower bound for suitable slopes. In particular it does not claim a solution to MO-506803. The use of character sums here is limited to choosing the row primes. No simultaneous-prime conjecture is used.

## 1. Statement

Write
$$
 P=a+b,\quad N=a-b,\quad H=a^2-2ab-b^2,\quad
 K=(a-b)^2+2b^2,\quad G=(a+b)^2+2a^2,\quad F=PNH.
$$
Use a fixed box $\mathcal B$ of positive area with closure inside $a>3b>0$, and let $(a,b)\in X\mathcal B$ be primitive integers. All five displayed factors have their natural size in this box. Let $M_0$ be fixed and divisible by 24. It can include arbitrary additional fixed small primes. For $d\ge1$ write $d^\circ$ for its prime-to-$M_0$ part and set
$$
 r=1*\chi_{-4},\qquad W(a,b)=r(P^\circ)r(N^\circ)r(H^\circ).
$$
For primitive pairs the three factors are coprime away from 2, hence $W=r(F^\circ)$. Using $r_2=4r$ at each positive argument changes the normalization by a factor 64. Fixed local valuations at the omitted primes can be restored if desired.

Put $L=\log\log X$, $Y=\log X$ and $m=2\lceil30L\rceil$. Choose two disjoint sets $\mathcal R_a,\mathcal R_b$ of $m$ distinct primes each, all 1 modulo $M_0$. For each set half the primes are in $[Y,2Y]$ and half in $[Y^3,2Y^3]$. Write $Q_a,Q_b$ for the products. Let
$$
 M=M_0\prod_{R\in\mathcal R_a\cup\mathcal R_b} R^{e_R},\qquad e_R\in\{1,2\}.
$$
Thus $\log M=O(L^2)$. Fix **any** primitive pair of residue classes modulo $M$ such that $a=0,\ b\ne0\bmod R$ for $R\in\mathcal R_a$ and $b=0,\ a\ne0\bmod R$ for $R\in\mathcal R_b$. The class modulo $R^2$, if prescribed, can require exact valuation one. No pairwise Legendre assumptions among the row primes are needed in this note.

For $J\in\{H,G,K\}$ let $\mathcal P_J$ be the set of primes outside $M_0$ occurring to odd order in $J$. Equivalently these are the prime divisors of the squarefree part of $J^\circ$. None of the row primes occurs. For each of the two choices
$$
 (\mathcal R,J)=(\mathcal R_a,G),\quad(\mathcal R_b,K)
$$
form the matrix over $\mathbb F_2$ whose rows are $R\in\mathcal R$, columns are $p\in\mathcal P_H\sqcup\mathcal P_J$, and entries are $[p]_R$, the nonsquare bits of $p\bmod R$.

The sum of each group of columns is zero. Indeed $H,G,K$ at the first group of rows are $-b^2,b^2,3b^2$, and at the second group they are $a^2,3a^2,a^2$. Every factor supported at $M_0$ is a square modulo each $R$ by reciprocity. For primitive pairs the column groups are disjoint since outside 2 the identities $G+H=4a^2$ and $K-H=4b^2$ exclude common factors with $H$.

**Theorem.** For every fixed $A>0$ and all sufficiently large $X$ the two row sets can be chosen so that, uniformly in all the prescribed residue classes and powers $e_R$ above,
$$
 \sum_{\substack{(a,b)\ \mathrm{as\ above}\\
   \text{either matrix has an additional kernel vector}}} W(a,b)
 \ \ll_{A,M_0,\mathcal B}\
 \frac{X^2}{M^2} L^{-A}.                                      \tag{1}
$$
An additional vector means one outside the span of the two column-group indicators, with an empty group omitted. The row sets can in fact be chosen from a proportion tending to one of the indicated choices.

Thus a weighted lower bound $\gg X^2 M^{-2}L^{-B}$ with any fixed $B$ on any subset of these slopes is sufficient for existence of simultaneous maximal rank on that subset, provided the lower bound holds for the selected row sets, or on a positive proportion of all row sets. No independence of the two matrices is needed. The exponent 60 in the row count is for convenience only.

## 2. Uniform means in a root lattice

Here and below implicit constants may depend on the fixed box and $M_0$. Write $V=X^2/M^2$. We record the two estimates
$$
 \sum W^2\ll V(\log X)^{12},                                          \tag{2}
$$
and, for $d=ht$ squarefree, prime to $M$, $h$ supported on primes $1\bmod8$,
$$
 \sum_{\substack{h\mid H,\ t\mid J\\\text{one specified root modulo }d}} W
 \ll \frac{V}{d}\,2^{\omega(h)}L^{C_0}.                               \tag{3}
$$
Here $C_0$ is an absolute fixed constant. The sum in (2) and both sums involving $W$ retain primitivity. Estimate (3) will only be used if either $t=1,\ h\le X\exp(2L^4)$, or $d\le\exp(L^3)$. A specified root means a congruence $a\equiv r_d b\bmod d$ with $H(r_d,1)=0\bmod h,\ J(r_d,1)=0\bmod t$. At the primes used, roots are simple and the leading coefficients are units. Primitivity ensures $b$ is a unit at such primes.

We give details of the input to the uniform bound from [Chan, Koymans, Pagano and Sofos, Theorem 1.9 and Definitions 1.1, 1.6](https://research-explorer.ista.ac.at/download/19363/20889/2025_JourNumberTheory_Chan.pdf#page=3). The fixed coset together with the root condition is a translate of $M\Lambda$, where
$$
 \Lambda=\{(u,v)\in\mathbb Z^2:u\equiv r_d v\bmod d\}
$$
has determinant $d$. For $t=1$ any shortest nonzero vector has length $\gg\sqrt d$ since $H$ is an anisotropic integral quadratic form over $\mathbb Q$, divisible by $d$ on this lattice. A reduced basis therefore has both lengths $\asymp\sqrt d$. In the small-$d$ case the longer basis vector is at most $O(d)=X^{o(1)}$. In both cases after the basis change the box has area $Z=\operatorname{area}(\mathcal B)V/d$ and perimeter $\ll Z^{1/2+o(1)}$. Also $Z\ge X^{1-o(1)}$.

For (3) use the positive integer sequence $c=(F/h)^\circ$ in these lattice coordinates, with no primitivity restriction. One has $W\le2^{\omega(h)} r(c)$ on primitive pairs, by the prime-power formula for $r$ and the condition on $h$. For (2) take $d=h=t=1,\ c=F^\circ$ and use $r(c)^2$. The extra row primes can be stripped from $c$ as well, since $F$ is always a unit there. The polynomial $F/h$ has integer coefficients in the new affine coordinates: at each prime of $h$ the linear relation on $a,b$ makes all coefficients of $H$ vanish modulo that prime. For every integer $l\le Z^{1/20}$, counting points in each residue class modulo $l$ in the transformed box gives
$$
 \#\{l\mid c\}=Z\,\beta(l)+O\!\left(lZ^{1/2+o(1)}+l^2\right)
             =Z\,\beta(l)+O(Z^{3/4}).
$$
Here $\beta$ is the multiplicative density given by the polynomial modulo $l$, set to zero on positive powers of primes dividing $M$. This is the additive error allowed in Definition 1.6. The integers $c$ are $\ll Z^5$ for large $X$. The implied constants are uniform. Formally one may take a countable disjoint union of boxes, indexed by the integer parameters, and let each weight select its own box.

At $p\nmid Md$ the local change of coordinates is invertible and
$$
 \beta(p)=\frac{2+\rho_H(p)}p+O(p^{-2}),\qquad
 \rho_H(p)=1+\left(\frac{2}{p}\right).
$$
Indeed these are distinct lines through the origin. Also $\beta(p^2)\ll p^{-2}$ by separating the origin from the smooth roots. At $p\mid d$ one can take $a=r_db+pz$ in local coordinates. At $p\mid h$, the factor $H/h$ is, up to a unit, $H(r_db+pz,b)/p$, a binary quadratic form with the same unit discriminant as $H$. Its reduction contains a nonzero $bz$ term. At $p\mid t$ the reductions of $P,N,H$ in these coordinates need not be independent. Each is a unit times a power of $b$ modulo $p$, since $J$ has no common root with $F$ outside 2 and 3. Thus $\beta(p)\ll1/p$ at the exceptional primes as well.

For clarity, the uniform decay $\beta(p^j)\ll p^{-j/6}$ follows by assigning at least $j/3$ valuation to one of $P,N,H/h$. The linear forms have a unit coefficient. At $p\mid h$ the quadratic has unit discriminant, so it either splits into two independent unit-content linear forms over $\mathbb Z_p$ or is anisotropic modulo $p$ on primitive vectors. The same applies away from $Md$. At $p\mid t$, $H(r_db+pz,b)$ may have discriminant divisible by $p^2$, but modulo $p$ it is a nonzero multiple of $b^2$. For valuation at least three one must have $p\mid b$. Writing $b=pb'$ gives $p^2H(r_db'+z,b')$, with an invertible change of variables and the extra probability factor $1/p$. This proves the stated bound with a uniform constant. These bounds imply all three density conditions of Definition 1.1 by Mertens' estimate and monotonicity in $j$. The functions $r$ and $r^2$ satisfy Definition 1.2 by their divisor bounds.

Theorem 1.9 bounds the mean of $f(c)$ by a constant times the product over $p\le Z$ of
$$
 (1-\beta(p))\left(1+\sum_{j\ge1} f(p^j)\beta(p^j)\right),
$$
with finitely many small factors harmless. At ordinary primes the powers $j\ge2$ contribute $O(p^{-2})$, by monotonicity up to $j=12$ and the decay just proved thereafter. At primes of $d$ the corresponding estimate is $O(1/p)$. For $f=r$ the first-order logarithm at ordinary primes is
$$
 \frac{\chi_{-4}(p)(2+\rho_H(p))}{p}.
$$
Its sum over all ordinary primes before deleting divisors of $Md$ is bounded, by the two nonprincipal characters $\chi_{-4}$ and $\chi_{-4}(\frac2\cdot)$. Removing and bounding the exceptional primes costs at most $\exp(O(\sum_{p\mid Md}1/p))\ll L^{C_0}$ by the usual bound on the prime divisors of an integer of polynomial size. For $f=r^2$ the positive first-order coefficient is at most 12 at every ordinary prime and $d=1$. This proves (2) and (3).

## 3. Choosing the rows to detect small products

For either row set, write $Q=\prod R$ and $\mathcal D_Q$ for the squarefree $d>1$ prime to $M_0$ with $(d/R)=1$ at every row. For every fixed $B>0$ one can arrange
$$
 \sum_{\substack{d\in\mathcal D_Q\\d\le\exp(L^3)}}\frac{8^{\omega(d)}}d
 \ll_B L^{-B}.                                                       \tag{4}
$$
This holds simultaneously for the two row sets with probability tending to one. Choose the row primes uniformly without replacement within each interval. The two row sets can be made disjoint by sampling distinct primes in both groups. Each one separately has the required uniform marginal law.

For $Z=Y,Y^3$ let $\mathcal T_Z$ be the candidates in $[Z,2Z]$ and
$$
 \gamma_Z(d)=|\mathcal T_Z|^{-1}\sum_{R\in\mathcal T_Z}(d/R).
$$
We have $|\mathcal T_Z|\asymp Z/\log Z$ for fixed $M_0$. The probability that all the $m/2$ selections from that interval give $+1$ is at most $((1+\gamma_Z(d))/2)^{m/2}$, since sampling without replacement only decreases this probability.

For $d\le L^D$ with fixed $D$, Siegel–Walfisz gives $\gamma_Z(d)=o(1)$ uniformly. Indeed on the candidates $(d/R)=(R/d)$, a nonprincipal quadratic character modulo the odd squarefree $d$ coprime to $M_0$, and $M_0 d$ is at most a fixed power of $\log Z$. For $d\asymp U_1$ in the remaining range, the [classical multiplicative large sieve, Theorem 4 in Vaughan's notes](https://personal.science.psu.edu/rcv4/571s25/Class571-05.pdf) and its dual give
$$
 \sum_{d\asymp U_1}^{*}|\gamma_{Y^3}(d)|^2
 \ll \frac{U_1^2+Y^3}{|\mathcal T_{Y^3}|},\qquad
 \sum_{d\asymp U_1}^{*}|\gamma_Y(d)|^2
 \ll \frac{U_1+Y^2}{|\mathcal T_Y|}.                                 \tag{5}
$$
The star restricts to odd squarefree integers prime to $M_0$. In the first inequality use the primitive characters $(\,\cdot\,/d)$ and coefficients supported on the candidates $R$. In the second use the dual inequality with the primitive characters $(\,\cdot\,/R)$ and coefficients $1$ on the candidates. The character at $d=1$ is not needed.

Use the first bound if $U_1\le Y^{3/2}$ and the second otherwise. The fraction with $|\gamma|>1/2$ is $\ll L/U_1$ in the first case and $\ll L/\sqrt Y$ in the second. By Cauchy–Schwarz and $\sum_{d\le u}64^{\omega(d)}\ll u(\log(2u))^{63}$, the contribution of such exceptions to the weighted harmonic sum on one dyadic interval is at most the square root of that fraction times $O((1+\log U_1)^{32})$. The elementary moment estimate follows from $64^{\omega(d)}\le \tau_{64}(d)$ and repeated harmonic summation. There are $O(L^3)$ intervals. Taking $D$ sufficiently large, the total exceptional contribution is $\ll_B L^{-2B-2}$. For all other $d$ the probability is at most $(3/4)^{m/2}$, and the unrestricted harmonic weight up to $\exp(L^3)$ is $O(L^{24})$. This proves (4) by expectation and Markov's inequality. All bounds in this choice concern only the row primes and are independent of the final coset.

## 4. Counting all disclosed divisors away from the balanced range

For an additional kernel vector, take its selected primes in each of $\mathcal P_H,\mathcal P_J$ and form their products $h,t$. Independently replace a selection by its complement in the same group if that gives the smaller product. It is still a kernel vector and
$$
 1<d=ht,\quad h\le\sqrt H,\quad t\le\sqrt J,\quad d\in\mathcal D_Q .
$$
Whenever $W>0$, every prime in $\mathcal P_H$ is $1\bmod4$, and the condition $p\mid H$ forces $(2/p)=1$, hence it is $1\bmod8$. Thus these $h$ have exactly the support required in (3).

For $d\le\exp(L^3)$ sum (3) over the possible allocations and roots. There are at most $4^{\omega(d)}$ choices since each prime has at most two roots for each of $H,J$. Formula (4) makes the total $\ll_A V L^{-A}$ by choosing $B$ large enough.

For the intermediate range
$$
 \exp(L^3)< d \le D_*:=X^2\exp(-L^4)
$$
we first count without weights. Each specified root lattice with shortest-vector length $\lambda$ gives at most
$$
 O\left(\frac{V}{d}+\frac{X}{M\lambda}+1\right)
$$
points in the coset, by a reduced basis or the planar lattice point estimate. For its main term we use [Shiu's theorem, as stated in Pollack's Theorem A](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1) for $4^{\omega(d)}$. There are $\varphi(Q)2^{-m}$ permitted residue classes modulo $Q$, with $Q=\exp(O(L^2))$. Throughout the range the modulus is smaller than the square root of the interval scale. Dyadic summation gives
$$
 \sum_{\substack{\exp(L^3)<d\le D_*\\d\in\mathcal D_Q}}
 \frac{4^{\omega(d)}}{d}\ll 2^{-m}(\log X)^4.                         \tag{6}
$$

The total error admits a direct geometric bound. Count lattices with roots and allocations as above, including multiplicities and temporarily dropping the row restrictions. For each $D\ge2$, their number for $d\le D$ is $\ll D(\log(2D))^3$. All shortest vectors have length $O(\sqrt D)$ by Minkowski's bound. The number of lattices with shortest vector of length $\le Z_1$ is
$$
 \ll \sum_{0<\|w\|\le Z_1}5^{\omega(|H(w)J(w)|)}
 \ll Z_1^2(\log(2Z_1))^{C_1}.                                      \tag{7}
$$
Indeed for a fixed vector and each prime of $H(w)J(w)$ one can omit it or use at most four labelled roots. This remains valid for nonprimitive vectors. Both quadratics are anisotropic over $\mathbb Q$, so the product never vanishes on the indicated vectors. For the last bound one may apply the same Chan–Koymans–Pagano–Sofos upper bound to $5^{\omega(\cdot)}$ on the product of the two fixed quadratic forms, or argue as follows. By Cauchy–Schwarz it suffices to bound the sums for $25^{\omega(|H(w)|)}$ and $25^{\omega(J(w))}$. Each value $u$ of either norm has $O(\tau(|u|)\log(2Z_1))$ representations in this box. Its principal ideal in $\mathbb Z[\sqrt{2}]$ or $\mathbb Z[\sqrt{-2}]$ is one of at most $\tau(|u|)$ ideals of norm $|u|$. For a fixed principal ideal its generators in the box differ by units. There are boundedly many units in the imaginary case and $O(\log(2Z_1))$ possible powers of a fundamental unit in the real case, since both embeddings of a nonzero generator have absolute values between $c/Z_1$ and $C Z_1$. The linear transformations giving the norms are invertible over $\mathbb Q$. Finally $25^{\omega(u)}\tau(u)\le\tau_{50}(u)$ by the prime-power formulas. This proves (7).

Grouping shortest lengths dyadically gives $\sum_{d\le D}\sum_{\text{roots}}1/\lambda\ll\sqrt D(\log(2D))^{C_2}$. Thus the error from all intermediate lattices is
$$
 \ll ((X/M)\sqrt{D_*}+D_*)(\log X)^{C_3}
 \ll_A V(\log X)^{-A}
$$
for every fixed $A$. By (6) the unweighted number of intermediate bad pairs is $\ll V(\log X)^{-30}$, since $60\log2>34$. Estimate (2) and Cauchy–Schwarz give a weighted total $\ll V(\log X)^{-9}$.

## 5. The almost balanced products

If $d>D_*$, then $h\gg X\exp(-L^4)$, since $t\ll X$. By the choice of the smaller product, its complement $h'$ in $\mathcal P_H$ is at least as large. Since $hh'\le H\ll X^2$, both $h,h'$ lie in
$$
 [X\exp(-2L^4), X\exp(2L^4)].
$$
We will show that the weighted mass of this event is $\ll V(\log X)^{-c}$ for some fixed $c>0$. This step does not discard an unweighted density-zero set in a possibly thinner family.

Let $\nu(H)$ count the distinct prime divisors of $H$ which are $1\bmod8$ and outside $M$. Set $k=\lfloor0.02 L\rfloor$. When $\nu(H)>1.1L$, at least half of its $k$-element subsets have product at most $X^{1/2}$. In fact the average logarithm of the product is at most $k\log H/\nu(H)<0.1\log X$ for large $X$. Count such subsets and use (3) for $t=1$. Each selected prime carries a weight two and has at most two roots, hence
$$
 \sum_{\nu(H)>1.1L} W
 \ll V L^{C_0}\,
 \frac{(\sum_{p\le C X^2,\ p\equiv1\bmod8}4/p)^k}
 {k!\binom{\lfloor1.1 L\rfloor}{k}}
 \ll V L^{C_0}\left(\frac{L+O(1)}{1.08L-O(1)}\right)^k.
$$
Here Mertens in the fixed progression $1\bmod8$ was used. This is $\ll V(\log X)^{-c}$ for a positive absolute $c$.

Otherwise one of $h,h'$ has at most $0.55L$ prime factors. Denote that product by $h_1$. It is squarefree and entirely supported on primes $1\bmod8$. Again sum (3) over its roots with $t=1$. After removing $V L^{C_0}$ it suffices to bound
$$
 \sum_{h_1}\frac{4^{\omega(h_1)}}{h_1}
 \le 2^{0.55 L}
 \sum_{\substack{X\exp(-2L^4)\le l\le X\exp(2L^4)\\
                     p\mid l\Rightarrow p\equiv1\bmod8}}
 \frac{2^{\omega(l)}}l.
$$
By Shiu's theorem on each dyadic interval the last harmonic sum is $\ll L^4(\log X)^{-1/2}$: the prime sum in its exponential is $(1/2)\log\log X+O(1)$. Since $0.55\log2<1/2$, this gives the required power saving, including the factor $L^{C_0}$. This completes the proof of (1).

## 6. Scope of the lower bound needed

The same selected primes work for every admissible coset. One may sum the bounds over all classes with $v_R(a)=1,\ R\nmid b$ in the first group and $v_R(b)=1,\ R\nmid a$ in the second. For example, imposing these exact valuation conditions at all the row primes and one fixed primitive coset modulo $M_0$ replaces the total scale $V$ in (1) by
$$
 \frac{X^2}{M_0^2}\prod_{R\mid Q_a Q_b}\frac{(1-1/R)^2}{R}.
$$
This follows by counting the admissible pairs modulo $R^2$. The weighted lower bound must be on this same scale, up to a fixed inverse power of $L$. If estimates for the lower bound are available only at a fixed modulus with no uniformity as the row primes increase, they do not by themselves suffice.

The theorem does not force the individual $K,G,H$-prime local conditions for a fixed prescribed $n$. It also does not say that a rectangular full-column-rank symbol matrix automatically makes the entire Selmer dimension three. Any such deduction needs the separate choice of the twisting signs and a proof comparing local Kummer images.
