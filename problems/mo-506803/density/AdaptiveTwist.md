# From an initialized slope family to a density statement

This is a reduction with the **initialization hypothesis** of Section 2. All bounds for the later filters are uniform in that initial family. The conclusion concerns density, not the universally quantified quartic equation. The point-existence implication uses the same external low-corank BSD input as [PrimeTwist.md](PrimeTwist.md).

## 1. Deterministic lemma with a fixed part of the coefficient

Write $n=d p_*$ with $n$ squarefree, $(n,290)=1$ and $p_*>7$ prime. Take a slope in the congruences of [PrimeTwist.md, Section 1](PrimeTwist.md) and also impose $a\equiv1,\ b\equiv7\bmod49$ (so $v_7(b)=1$). In this note use
$$
 b_0=b/(128\cdot3\cdot7),\qquad
 F_0=a b_0 P M H K g,\qquad g=G/9.
$$
Assume $F_0$ is squarefree and coprime to $42d$, $H,K,g>1$, and every prime of $PMH$ is $1\bmod4$. Put
$$
 \mathcal T(d)=\{7\}\cup\{t\text{ prime}:t\mid d,\ t>7\}.
$$
Require $(KH/t)=(-GH/t)=1$ for primes $t\mid d,\ t>7$. Use regular rows $q\mid a$ and $q\mid b_0$, all $1\bmod24$. The respective matrices have columns
$$
 (\text{primes of }H,\ \text{primes of }g,\ \mathcal T(d)),\qquad
 (\text{primes of }H,\ \text{primes of }K,\ \mathcal T(d))
$$
and entries $[s]_q$ for each column $s$. Assume their kernels are exactly the spans of the indicators of their first two groups, with zero in all $\mathcal T(d)$ columns. In addition take separate primes of $a$ congruent to $23,13,17\bmod24$ and a separate prime of $b_0$ congruent to $17\bmod24$.

Fix any unit class of $p_*$ modulo $24$ and any signs $(p_*/t)$ for $t\in\mathcal T(d)$. There exists a successful assignment of $(p_*/q)$ for $q\mid F_0$. More precisely, for any prime $p_*$ with this pattern, prime to $42d F_0$, the covering is in a Selmer group of dimension three.

To prove this, clear the two valuations at $p_*$ exactly as in [PrimeTwist.md, Sections 3–5](PrimeTwist.md). At the old coefficient primes $t>7$ the normalized class $\alpha=(-GK,HK)$ is a pair of square units by the required symbols. At $3$ it is a pair of squares since $G=9g$ with $g\equiv2\bmod3$, and $H,K\equiv1\bmod3$. At $7$ its two square classes are represented by $-3a^4,a^4$, both squares. These arguments work whether or not $3,7$ divide $d$. At $2$, infinity and the moving slope primes use exactly the checks of Section 4 of that note. Set $(n/q)=(V/q)$ for $q\mid K$ and $(n/q)=(U/q)$ for $q\mid gH$ by choosing the single remaining sign of $p_*$. All linear-prime signs of $p_*$ on $ab_0 PM$ remain adjustable. Flipping one of them preserves all other local tests, since the local class at each prime of $6d\cdot7$ has been fixed. The same Hilbert argument therefore forces a choice with every normalized element having zero valuation at all prime factors of $ab_0 PM$.

At termination write $c=C K_1 g_1,d'=D K_1 H_1$, with $d'$ the second Kummer coordinate, and the subscripts denoting products of subsets. Here $C$ is supported on $-1,2,3,\mathcal T(d)$ and $D$ on $3,\mathcal T(d)$, since $d'$ is positive and odd modulo squares. The regular rows give the first matrix applied to the subsets and the exponents of $CD$ on $\mathcal T(d)$, and the second applied to the subsets and the exponents of $D$ there. Thus the quadratic exponents are uniform in each group, and all the $\mathcal T(d)$ exponents vanish. The extra $b_0$ prime $17\bmod24$ kills the remaining possible $3$ in $D$, since $H,K$ specialize to $a^2$ and $3$ is nonsquare there. The three extra $a$ primes and the $5\bmod8$ factors of $P$ and $M$ now give precisely the identity and $\alpha$ as in Section 6 of that note. This proves the lemma.

In particular the prime $7$ is a column even when $7\nmid n$, since it could otherwise occur in $C$ from the denominator. It occurs only once if $7\mid n$. No regular row progression should force $(7/q)=1$ identically.

## 2. The initialization hypothesis

Let $N$ tend to infinity, $\lambda=\log\log N$, and choose $O(\lambda)$ predetermined scales $Y$ with
$$
 L=\log\log Y\in[0.09\lambda,0.11\lambda],\quad
 z=(\log Y)^{10000},\quad Z=\exp(L^4),\quad R=\lfloor2\lambda\rfloor .
$$
For sufficiently large $N$ one has $z<Z<Y^{1/5}$. Work only with admissible squarefree $n\le N$ and $\omega(n)\le R$. At a scale let $n_s$ be the product of the prime factors of $n$ at most $Z$.

Suppose that outside $o(N)$ integers, simultaneously at the scales in question, there is a probability distribution on slopes **with labels specifying the row sets**, chosen as a function of $n_s$ and the scale alone. Require the following.

1. Each labelled slope lies in $4Y<a<5Y,\ Y<b<6Y/5$ and satisfies Section 1 with $d=n_s$, including the two matrix tests. Every prime of $F_0$ exceeds $z$. There are at most $60L$ prime factors of $F_0$ outside the regular and extra rows.
2. Each regular row set has $m_0=2\lceil100L\rceil$ members. The product of each set has logarithm $O(L^2)$, uniformly. There are the four separate rows of Section 1.
3. The marginal probability $w(a,b)$ on unlabelled slopes satisfies $\sum w(a,b)^2\le Y^{-2+o(1)}$ uniformly.
4. For each prime $q>z$ the probability that $q\mid F_0$ is at most $(\log Y)^{-4980}$.

Only the existence of these initial distributions is assumed in this note. The following normalization shows precisely how weighted initial estimates imply conditions 3–4.

### Mixing normalized row choices

Take $M_0=256\cdot27$ with the fixed residue requirements at $2,3$ as in Section 1. The prescriptions at $7$ use a separate modulus $49$. The ordinary row primes are sampled in the class $1\bmod24$, without imposing a class modulo $7$ or the other small coefficient primes. Suppose a proportion at least $L^{-C}$ of the row choices are good, where the sampling is uniform without replacement in the specified fixed residue classes and intervals. For example each such interval can be $[T,2T]$ with $T=(\log Y)^{10001}$ or its cube. The four extra primes are also sampled in the prescribed classes. The initial exclusion of at most $R$ coefficient primes makes no difference to the bounds below.

For a good labelled row choice $\ell$, write $M_\ell=Y^{o(1)}$ for its full congruence modulus, including the small-prime conditions and row powers. Let the allowed cosets be distinct, numbering $h_\ell\ge1$, and write $V_\ell=h_\ell Y^2/M_\ell^2$. Let $W(a,b)\ge0$ be the slope weight and $\mathcal G_\ell$ the subset satisfying all initialized conditions, including the rank and support-size bounds. Suppose uniformly in good choices that
$$
 B_\ell=\sum_{\mathcal G_\ell} W\gg V_\ell L^{-C},\qquad
 \sum_{\mathcal G_\ell} W^2\ll V_\ell(\log Y)^{12}.
$$
Choose $\ell$ uniformly among good choices, then choose $(a,b)$ with probability $w_\ell(a,b)={\bf1}_{\mathcal G_\ell} W(a,b)/B_\ell$. This gives equal probability to each good row choice regardless of its mass. Since $V_\ell\ge Y^{2-o(1)}$ we have
$$
 \sum w(a,b)^2=\sum\big(\mathbb E_\ell w_\ell(a,b)\big)^2
 \le\mathbb E_\ell\sum w_\ell(a,b)^2
 \ll \max_\ell \frac{L^{2C}(\log Y)^{12}}{V_\ell}
 \le Y^{-2+o(1)} .
$$
This proves condition 3 even if the same slope occurs with many labels.

Fix $q>z$. Its probability of appearing among the row primes is $O(L^{C+2}/z)$, by the prime number theorem in the fixed residue classes, since there are $O(L)$ draws and each candidate set has cardinality $\gg z/\log z$ before conditioning on good choices. If $q\mid M_\ell$ but is not a row, the initial small-prime unit conditions exclude $q\mid F_0$. Otherwise on each allowed coset the divisibility $q\mid F_0$ lies on at most ten projective lines modulo $q$. For each finite slope, fix $b$ and count $a$ in the resulting class modulo $qM_\ell$. Interchange the coordinates for the line at infinity. The number of pairs on the cosets is
$$
 \ll h_\ell(Y/M_\ell)(1+Y/(qM_\ell))
 = V_\ell\, O(1/q+M_\ell/Y).
$$
Cauchy–Schwarz with the second-moment bound, followed by division by $B_\ell$, now gives conditional probability
$$
 \ll L^C(\log Y)^6\big(q^{-1/2}+Y^{-1/2+o(1)}\big).
$$
After averaging and adding the probability of a row occurrence this is at most $(\log Y)^{-4980}$ for all large $Y$, proving condition 4. The normalization is used only at initialization. Subsequent filters condition the full joint distribution of labels and slopes, without requiring each original label to keep a specified mass.

## 3. Filtering one new coefficient prime

Skip the largest prime factor $p_*$ of $n$ until the end. Consider a scale with no prime factor of $n$ in $(Y^{1/5},Y^{10}]$ and with $p_*\ge N^{1/(4\lambda)}>Y^{30}$. Process the remaining primes $p>Z$ of $n$ in increasing order. Retain the labelled slopes passing both of the following tests at each step.

* The residue condition of [MediumPrimes.md, Section 2](MediumPrimes.md) at $p$. This includes avoiding all the slope factors.
* In each matrix, the new column $([p]_q)_q$ is independent modulo the span of the previous columns.

Call a step successful if at least $1/16$ of the current mass survives, after which re-normalize. Stop counting at a first failed step. After at most $R$ successful steps the squared marginal mass is still $Y^{-2+o(1)}$, since it increases by at most $16^{2R}$ in total. The single-prime bound of condition 4 becomes at most $(\log Y)^{-4900}$, since $16^R\le(\log Y)^{62}$.

### Local condition for medium and large primes

For $Z<p\le Y^{1/5}$ the high-moment argument in [MediumPrimes.md](MediumPrimes.md) bounds the number in $P<p\le2P$ preserving less than $1/8$ of the mass by $O((\log Y)P^{o(1)})$. One may use its proof with the larger lower cutoff $Z$: the exponent $8B/\log Y=o(1)$ in that proof is uniform. Here $B$ is the logarithm of the full-box size times the squared marginal mass, enlarged to a common nonnegative bound.

For $p>Y^{10}$ there is a bound $O(PY^{-2+o(1)})$ for the same failure count, in each intersecting block with $P\ge Y^{10}/2$. Indeed the local indicator has the exact expression
$$
 \frac{1+(KH/p)+(-gH/p)+(-gK/p)}4 ,
$$
since all the factors are smaller than $p$ in absolute value. For any one of the three discriminant arguments $D=KH,-gH,-gK$, sum the slope probabilities with the same $D$ to get coefficients $u_D$. Each $D$ is odd and squarefree. The associated primitive quadratic character has conductor $|D|$ or $4|D|$, bounded by $O(Y^4)$, and agrees with $(D/p)$ at these primes. Distinct signed squarefree $D$ give distinct characters.

Each $D$ occurs for at most $Y^{o(1)}$ slopes. There are at most $\tau(|D|)$ choices of the two positive factors. Given $H,K$ or $H,G$ one recovers $a,b$ uniquely, using $K-H=4b^2,\ G+H=4a^2$ and $H=(a-b)^2-2b^2$ with $a>3b$. Given $K,G$, use $8H^2=6KG-K^2-G^2$ and $H>0$ first. Hence $\sum_D u_D^2\le Y^{-2+o(1)}$ by Cauchy–Schwarz. By the dual of [Vaughan, Chapter 5, Theorem 4](https://personal.science.psu.edu/rcv4/571s25/Class571-05.pdf#page=108),
$$
 \sum_{P<t\le2P}\left|\sum_D u_D\chi_D(t)\right|^2
 \ll (P+O(Y^8))\sum_D u_D^2\ll P Y^{-2+o(1)} .
$$
This sum is over all integers. If the average indicator is below $1/8$, at least one character average has absolute value at least $1/6$. The asserted bound follows.

### The next column

For each labelled slope and each matrix, the current column span has dimension at most $60L+R+1$, counting all primes of $H,g,K$ and all coefficient columns, including the fixed $7$. Its codimension is at least $117L$ for large $N$. Let $Q$ be the product of its regular row primes. For uniform units modulo $Q$ the sign vector is uniform by CRT. In any interval $P<t\le2P$ the number of **primes** with column in the span is therefore at most
$$
 O(P\,2^{-117L}+Q).
$$
This uses unrestricted integer residue counts, with at most $Q$ total boundary error. None of the tested primes is a row prime because $\log Q=O(L^2)$ and $p>Z$.

Average this upper bound over the **current** normalized probability of labelled slopes, and sum the two matrix bounds. Markov's inequality shows that the number of primes for which more than $1/16$ of the current mass fails either column test is
$$
 O\big(P\,2^{-117L}+\exp(O(L^2))\big).
$$
This does not require a union bound over the row sets. If neither local nor column failure occurs, at least $1/8-1/16=1/16$ of the old mass passes both tests.

### Counting the first failure

For each possible failed prime $p$ fix the complementary integer $d'=n/p$. Since $p>Z$, the small part is determined by $d'$ and the scale. The skipped largest prime, being distinct from the failed prime, is also determined by $d'$. The weights before the failure are among the at most $R+1$ prefix distributions constructed from the increasing list for $d'$, skipping its largest factor and stopping after any failure. We may define the process on these prefixes even if the full integer would not ultimately meet the gap requirement. Cases with an uninitialized small part are counted separately.

Sum the preceding bounds over $d'\le N/P$ and dyadic intervals. Up to constants the resulting relative exception is bounded by
$$
 (R+1)\left(
 (\log Y)Z^{-1+o(1)}
 +(\log N)Y^{-2+o(1)}
 +(\log N)2^{-117L}
 +\frac{\exp(O(L^2))}{Z}
 \right).
$$
This is $o(1/\lambda)$ because $117\cdot0.09\log2>7$. A union bound over $O(\lambda)$ scales now applies. The possible previous distributions are determined before testing the prime.

## 4. Disjoint supports and the final prime

For a completed filter the support of each slope outside $2,3,7$ has at most $s=460L+8$ prime factors. Each such prime occurs with probability at most $(\log Y)^{-4900}$. Greedily select
$$
 m=\lfloor(\log Y)^{4000}\rfloor
$$
labelled slopes with disjoint sets of prime factors of $F_0$. At each step the excluded probability is at most $ms(\log Y)^{-4900}<1$ by a union bound. The chosen collection can be a deterministic function of $d=n/p_*$ and the scale alone. All the primes of $F_0$ are coprime to $d$ by the preceding local filters and initialization.

Enumerate the unit classes of $p_*$ modulo $24$ and the signs at $\mathcal T(d)$. There are at most $8\cdot2^{R+1}$ choices. For each choice and each selected slope, Section 1 gives one successful assignment at all primes of its $F_0$. For a fixed enumerated pattern count integers $t$ in $P<t\le2P$, $P\ge Y^{30}/2$, which meet none of its assignments.

For a single assignment the complete density $\rho_i$ is the product of $(1-1/q)/2$ over its support. Therefore $\rho_i\ge2^{-s-1}$, since the support has size at most $s$ and each prime exceeds $z$. Two different assignments on different slopes have complete joint density $\rho_i\rho_j$ by disjointness. The modulus of one assignment is at most $O(Y^{10})$ because $F_0$ has total degree ten before fixed scalings, so the product modulus of two is at most $O(Y^{20})$. On the integer interval each single or double mean differs from its complete density by $O(Y^{20}/P)$. Writing $S$ for the count of assignments met and $\mu=\sum_i\rho_i$, expansion gives
$$
 \mathbb E (S-\mu)^2\ll\mu+m^2Y^{20}/P,\qquad
 \Pr(S=0)\ll 2^s/m+2^{2s}Y^{20}/P .
$$
The event that the actual prime fails implies that it misses all assignments for its actual enumerated pattern. Thus we may take a union bound over patterns on **all** integers $t$ without imposing those patterns in the moment calculation. No independence between mutual Legendre symbols and the assignment events is required.

For each interval sum over $d\le N/P$, then sum the $O(\log N)$ intervals and the $O(\lambda)$ scales. The relative error is
$$
 \ll \lambda(\log N)2^{R+1}\big(2^s/m+2^{2s}Y^{-10}\big)=o(1)
$$
uniformly, since $s\le460L+8$ and $L\ge0.09\lambda$. These counts may include composites in the upper bound, even though the deterministic lemma is applied only at the actual prime.

## 5. Choosing an empty interval

The remaining elementary exclusions are independent of the slope construction. The integers with $\omega(n)>2\lambda$ have density tending to zero since $\sum_{n\le N}2^{\omega(n)}\ll N\log N$ and $2\log2>1$. Discard $n<\sqrt N$ as well. Since $n$ is squarefree and $\omega(n)\le2\lambda$, its largest prime factor is at least $N^{1/(4\lambda)}$, which exceeds $Y^{30}$ at every scale because $\log Y\le(\log N)^{0.11}$.

Choose $\asymp\lambda$ of the scales in the specified range with consecutive $L$ values separated by the constant $\log 60$. Then the intervals $(Y^{1/5},Y^{10}]$ are disjoint. For an integer uniform up to $N$ the probability of avoiding all primes of one interval equals its product $\prod_p(1-1/p)$ plus $o(1)$, uniformly. The same holds for every pair of intervals. Indeed the harmonic mass is bounded uniformly by Mertens' theorem, so the two Bonferroni truncations at consecutive orders $\lfloor\lambda\rfloor,\lfloor\lambda\rfloor+1$ have vanishing tails for the product. Their accumulated counting error is $N^{-1+o(1)}$, since the number of divisor products in the truncations is at most $(1+Y_{\max}^{10})^{O(\lambda)}=N^{o(1)}$. Each individual product tends to $1/50$ uniformly by Mertens' theorem. The number of empty intervals consequently has mean $\asymp\lambda$ and variance $o(\lambda^2)$, so it is positive outside $o(N)$ integers.

**Conclusion under initialization.** Except for $o(N)$ admissible squarefree integers, there is a scale with the required gap, all filters succeed there, and the actual largest prime meets a selected assignment. Section 1 proves the Selmer assertion. The unconditional arithmetic of Sections 1 and 3–5 isolates the needed input in Section 2. It does not establish that input, nor does a density-one conclusion give a proof for every coefficient.
