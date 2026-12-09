# A lower bound for the weighted slopes in growing row progressions

This argument is for the distribution in the twisting prime. The order of the two limits matters. The argument does not supply a successful slope for a specified prime.

## 1. Family and claim

Write $\chi=\chi_{-4}$, $r=1*\chi$, and fix the box $4X<a<5X$, $X<b<6X/5$. Put
$$
 P=a+b,\quad N=a-b,\quad H=a^2-2ab-b^2,\quad K=H+4b^2,\quad G=4a^2-H,\quad F=abPNHKG.
$$
Take a fixed primitive pair of congruences modulo $M_0=256\cdot27$ such that $a\equiv5\bmod8$, $a\equiv1\bmod27$, $b\equiv128\bmod256$, $b\equiv3\bmod27$. All of $P,N,H$ are positive, coprime to 6 and 1 modulo 4. Write $L=\log\log X$ and $z=(\log X)^D$, with $D=10000$ fixed.

Let $Q=Q_aQ_b$ be a squarefree product of primes greater than $z$, with $O(L)$ factors and $\log Q=O_D(L^2)$. Fix the constants in these size bounds in advance. At primes of $Q_a$ require $v_q(a)=1,\ v_q(b)=0$, with the roles reversed at $Q_b$. Write
$$
 V=\frac{X^2}{M_0^2}\prod_{q\mid Q}\frac{(1-1/q)^2}{q}
 \asymp X^2/Q .
$$
Uniformly for these choices, the total of $W=r(P)r(N)r(H)$ over pairs as above having no prime $5\le q\le z$ dividing $F$, and with $q^2\nmid F$ at every $q>z$, is
$$
                       \gg_D V L^{-C} .                              \tag{1}
$$
Here $C$ is an absolute constant. In particular the pairs are primitive. At each prescribed row prime all the other factors are units, by substitution of $a=0$ or $b=0$.

We use a divisor switch on $P$ over a much wider middle range than a fixed power of $\log X$. The method follows [Destagnol, §§4.2–4.3](https://arxiv.org/pdf/1509.07060#page=16). We give the uniformity argument because applying the coefficient-dependent error in that paper directly at the present growing moduli would not suffice.

## 2. Lower inclusion-exclusion and the middle divisors

For $J$ the largest odd integer at most $L$, define
$$
 B(F)=\sum_{\substack{d\mid F,\ d\ \mathrm{squarefree}\\
                 p\mid d\Rightarrow 5\le p\le z,\ \omega(d)\le J}}\mu(d).
$$
Bonferroni gives $B(F)\le {\bf1}_{(F,\prod_{5\le p\le z}p)=1}$. The weight is nonnegative. Also $d\le \exp(DL^2)$. We first allow nonprimitive pairs. Set $Y=X^{1/2}\exp(-L^4)$. Write
$$r(P)=2\sum_{j\mid P,\, j\le Y}\chi(j)+C(P),\qquad
 C(P)=\sum_{j\mid P,\,Y<j<P/Y}\chi(j).$$
The identity uses $\chi(P)=1$, including the convention at a square. Keep $B(F)$ together until the middle-term error has been bounded. The estimate
$$
 \sum_{(a,b)} |C(P)|r(N)r(H)|B(F)|
 \ll_D \frac XQ(1+L)^{C_1}\sum_{P\asymp X}|C(P)|2^{\omega_{\le z}(P)}
$$
follows from $|B(F)|\le 2^{\omega_{\le z}(F)}$ and the [fixed-sum estimate](FixedPMean.md), including nonprimitive pairs. Indeed for fixed $P$ there is only one residue for $N$ modulo $Q$, namely $-P$ at $Q_a$ and $P$ at $Q_b$, and $(P,Q)=1$. Dropping the exact-valuation and other restrictions in this upper bound is legitimate. The function $\omega_{\le z}$ counts distinct prime divisors up to $z$.

Here are the details for the last one-variable sum. The set $\mathcal E$ of $P\asymp X$ with a middle divisor has size $O(X(\log X)^{-\delta})$ for some $\delta>0$. The integers with $\Omega(P)>1.5L$ have this bound by weighting by $(3/2)^{\Omega(P)}$. For the others write $P=de$ with both factors between constant multiples of $\sqrt X\exp(\pm L^4)$. One has $\Omega(d)\le0.75L$ or $\Omega(e)\le0.75L$. Count in $O(1+L^4)$ dyadic intervals for the smaller-$\Omega$ factor, using $(3/4)^{\Omega(d)}$ and summing the trivial $O(X/d)$ bound on the other factor. The estimates used here are $\sum_{j\le Z} t^{\Omega(j)}\ll_t Z(\log Z)^{t-1}$ for fixed $0<t<2$, the elementary Selberg–Delange mean value for the Dirichlet series $\prod_p(1-tp^{-s})^{-1}$. The two savings before the polynomial in $L$ are $1.5\log(1.5)-0.5$ and $0.25+0.75\log(0.75)$, both positive.

By [de la Bretèche and Tenenbaum, Theorem 1.1, equation (1.5)](https://tenenb.perso.math.cnrs.fr/PPP/Delta%28n%2Cchi%29.pdf#page=3) with the real nonprincipal character $\chi$ and $g=1$,
$$
 \sum_{j\ll X}\Delta(j,\chi)^2\ll_\varepsilon X(\log X)^{\varepsilon}
$$
for every fixed $\varepsilon>0$. One may use a moment $2t$ with $t>1$ sufficiently close to 1 and Hölder, since the exponent in (1.5) tends to zero and $y=1,z(g)=0$. Here $\Delta$ bounds the absolute character sum over divisors in any logarithmic interval of length at most 1. Thus $|C(P)|\ll(1+L^4)\Delta(P,\chi)$. Also
$$
 \sum_{j\ll X}16^{\omega_{\le z}(j)}
 \ll X\prod_{p\le z}(1+15/p)\ll_D X(1+L)^{15}
$$
by expansion. Hölder with exponents $2,4,4$ on $\Delta,2^{\omega_{\le z}},{\bf1}_{\mathcal E}$ now bounds the middle term by $O_D(V(\log X)^{-\delta'})$ for a fixed $\delta'>0$. For example take $\delta=1/40$ and $\varepsilon=1/200$, leaving a saving before powers of $L$ of $\delta/4-\varepsilon/2>0$.

## 3. Counting the short divisors uniformly

In $r(N)$ and $r(H)$ use the sum over $j^2\le N$ plus the sum over $j^2<N$, respectively the two analogous sums for $H$. These identities use $\chi(N)=\chi(H)=1$. In each of the four resulting sums the ranges for the divisors of $P,N,H$ are bounded by $Y,C_2\sqrt X,C_2X$. For a fixed triple of divisors the region is the box intersected with a bounded number of linear and quadratic inequalities. It has boundary length $O(X)$ of uniformly bounded semialgebraic complexity.

For each $d$ in the lower sieve take $R=M_0 Q^2d$. The initial conditions and $d\mid F$ are a union of residue classes modulo $R$. There are at most $\exp(O_D(L^2))$ such classes even after summing over $d$. The three divisor conditions are a signed union of lattices of multiplicity at most $\tau(j_3)^{C_3}$ for divisor triple $(j_1,j_2,j_3)$. The first two are linear. For an odd prime power $p^e\mid\mid j_3$ separate $i=\min(v_p(a),v_p(b))<\lceil e/2\rceil$. Divide both coordinates by $p^i$. The second divided coordinate is a unit for primitive solutions of $H=0$ modulo $p$. The ratio must be a root of $H(T,1)$ modulo $p^{e-2i}$, with at most two choices since the discriminant is 8. Enforce this by a linear congruence and subtract the sublattice where the second divided coordinate is divisible by $p$. The remaining case has both original coordinates divisible by $p^{\lceil e/2\rceil}$. All resulting lattices, including subtraction terms, satisfy the three divisibilities. Only odd divisors occur.

Intersect each lattice with a residue class modulo $R$. If nonempty this gives a translate of a sublattice whose shortest vector has length at least the original minimum $\lambda$. Its point count differs from area times the lattice density by $O(1+X/\lambda)$. For example, use a reduced basis, sum along lines parallel to its shorter vector, and bound the variation of the cross-section lengths by the boundary length. The same bound holds when inequalities are strict.

Put $T=X\exp(-L^4/2)$. The total number of lattice terms for one residue class is $\ll X^2\exp(-L^4)(\log X)^{C_4}$. For minima above $T$ use $1/\lambda\le1/T$. For the rest, group terms by a shortest nonzero vector $w$. When $P(w)N(w)\ne0$, the multiplicity is at most $\tau(|P(w)N(w)H(w)|)^{C_5}$. On $|w|\le B$ this has sum $\ll B^2(\log(2B))^{C_6}$. Indeed for each linear form use its $O(B)$ representations per value and ordinary divisor moments. For $H$ the equation $(a-b)^2-2b^2=j\ne0$ has $O(\tau(|j|)\log(2B))$ such representations: there are at most $\tau(|j|)$ integral ideals of norm $|j|$ in $\mathbb Q(\sqrt2)$ and generators differ by a unit. Both real embeddings are bounded by $O(B)$ and bounded below in absolute value by $|j|/O(B)$. Apply Hölder to the three divisor powers. Summing $1/|w|$ in dyadic ranges gives $\ll T(\log X)^{C_7}$. On either exceptional line $P(w)N(w)=0$ one free divisor costs at most $O(\sqrt X)$ choices, the other two divide fixed nonzero constants times the line parameter and its square. Their contribution to the sum of reciprocal minima is $O(\sqrt X(\log X)^{C_8})$. No nonzero vector has $H(w)=0$.

Consequently the total discrepancy over all triples and residue classes is
$$\ll X^2\exp(-L^4/2+O_D(L^2))+X^{3/2}\exp(O_D(L^2)),$$
negligible compared with $VL^{-A}$ for every fixed $A$.

## 4. Evaluation of the main term

After replacing each residue count by density times area, integrate over the original box and sum the divisors with the resulting pointwise upper bounds. Divide out the fixed real area and the density already in $V$. For each $d$ write
$$
 b_d(j_1,j_2,j_3)=\chi(j_1j_2j_3)
 {\mathbb P}\big(j_1\mid P,\ j_2\mid N,\ j_3\mid H,\ d\mid F\big)
$$
where the probability is the product of normalized Haar densities at finite places conditional on the initial congruences and exact row valuations. The notation denotes the divisibility of the corresponding polynomial values. At $p\mid d$ the local constant term includes the probability of $p\mid F$.

We justify passing to the rectangular infinite sum, including its uniformity. The three-variable Dirichlet series of $b_d$ factors as
$$
 L(1+s_1,\chi)L(1+s_2,\chi)L(1+s_3,\chi)
 L(1+s_3,\chi\chi_8)\, B_d(s_1,s_2,s_3),
$$
where $\chi_8(p)=(2/p)$ at odd primes. The sum of absolute coefficients of $B_d$, weighted by $(j_1j_2j_3)^{1/16}$, is at most $\exp(O_D(L^2))$. Indeed, away from $6Qd$ the three first-order probabilities are $1/p,1/p,(1+\chi_8(p))/p+O(1/p^2)$. At exponents $(i,j,k)$ the probability is at most $\min(p^{-i-j},(k+1)p^{-k})$ by linear independence and the quadratic root count. For the quadratic alone the probability is $(k+1-k/p)p^{-k}$ when it splits over $\mathbb Z_p$ into two independent linear factors, and $p^{-2\lceil k/2\rceil}$ when it is anisotropic modulo $p$. At total degree two the mixed term with one linear and one quadratic divisibility has probability $p^{-2}$, as the only common zero is the origin. At total degree at least three, $\max(i+j,k)\ge\lceil(i+j+k)/2\rceil$. These estimates make the corrected Euler product absolutely summable with the specified weight. At primes dividing $d$ the extra indicator can only reduce the probability bound. At the other exceptional primes the three polynomials are units. A bounded loss per exceptional prime suffices.

Each nonprincipal character has bounded partial sums. Their convolution in the third variable has partial sums $O(\sqrt T)$ by the Dirichlet hyperbola method. Partial summation and the weighted absolute bound for $B_d$ therefore give a power-saving error for rectangular truncation at the three cutoffs, whose minimum is $X^{1/2-o(1)}$. Explicitly, split off any coefficient of $B_d$ with a coordinate exceeding the square root of its respective cutoff, and use the weighted tail bound. For the remaining coefficients apply the character tail estimates in each coordinate. This gives $O(X^{-c}\exp(O_D(L^2)))$ for an absolute $c>0$, even summed over the sieve terms.

The full sum is the product of local factors (in prime order). At $p\nmid 6Q$, put
$$
 w_p=\mathbb E_p\prod_{J'=P,N,H}\sum_{j=0}^{v_p(J')}\chi(p)^j,\quad
 t_p=\mathbb E_p\left({\bf1}_{p\mid F}\prod_{J'=P,N,H}\sum_{j=0}^{v_p(J')}\chi(p)^j\right).
$$
The local factor is $w_p$ except that it is $t_p$ at $p\mid d$. At $2,3$ and the rows the factor is 1. By the same first-order calculation,
$w_p=1+\chi(p)(3+\chi_8(p))/p+O(p^{-2})$ and $t_p=O(1/p)$. Each $w_p>t_p\ge0$: avoiding the projective roots of $F$ is possible at every $p\ge5$. There are at most ten roots, at 7 only $H$ among the quadratics can have roots, and at 5 none can. Thus $\prod_{p\nmid6Q}w_p$ is bounded above and below by positive constants, by convergence of the nonprincipal prime character sums and $\sum_{q\mid Q}1/q=o(1)$.

Each of the eight short-divisor sums, counting the factor 2 for $P$, gives this same local main term. For the sieve put $\delta_p=t_p/w_p$. The sum of the $\delta_p$ over $5\le p\le z$ is $O_D(\log L)$. Truncating inclusion-exclusion at $J$ therefore differs from $\prod_{5\le p\le z}(1-\delta_p)$ by at most $\sum_{j>J}(O_D(\log L))^j/j!$, smaller than any fixed inverse power of $L$. The product is $\gg_D L^{-C}$ since $\delta_p<1$ and $\delta_p\ll1/p$. This proves the lower bound before excluding large square factors.

## 5. Square factors and primitivity

For $z<p\le\exp(L^3)$ outside the rows, the probability of $p^2\mid F$ is $O(1/p^2)$ by separation of the ten geometric roots outside 2 and 3, including the possible origin. Counting by CRT in the box gives total unweighted loss $\ll V/z+X\exp(O_D(L^3))$. For larger primes drop the progression altogether. If $p$ divides both coordinates count the lattice $p\mathbb Z^2$. Otherwise a linear factor must vanish modulo $p^2$, or a quadratic factor must do so. The linear contributions are $\ll X^2/\exp(L^3)+X^{3/2}$ by summing $O(X^2/p^2+X)$ up to $p\ll\sqrt X$. A primitive root lattice of a quadratic factor has minimum $\gg p$ since each nonzero value on it is a nonzero multiple of $p^2$ and each quadratic is irreducible. Summing $O((1+X/p)^2)$ over the bounded number of such lattices for $p\ll X$ costs $\ll X^2/\exp(L^3)+X\log X$. This also handles nonprimitive pairs by the first lattice above. The indicated use of 'primitive' here only means not both coordinates zero modulo $p$.

To pass to weights one can use the second moment in [the rank sieve](WeightedRankSieve.md) on primitive pairs. For nonprimitive pairs a direct bound suffices on **all** the row cosets. Apply the same Chan–Koymans–Pagano–Sofos upper bound to $PNH$, with the fixed multiplicative weight $f(p^e)=(e+1)^6$. This dominates $W^2$ by submultiplicativity of the divisor bound at a prime power. For $p\nmid 6Q$ the first-order probability is at most $4/p+O(p^{-2})$ with the usual geometric prime-power tail, as in the rank sieve. The resulting second moment is $\ll V(\log X)^{260}$, summing over the cosets; at row primes and 2,3 all three factors are units. Cauchy–Schwarz and $D=10000$ make all the stated losses $o(VL^{-A})$ for every fixed $A$. The retained pairs must be primitive, since a common prime would divide $F$ at least twice. This proves (1).
