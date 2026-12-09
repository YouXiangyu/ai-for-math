# A uniform progression with no upper bound on the number of factors on the A side

Let $n>1$ be squarefree, positive and coprime to $290$. Use the notation and the projected descent of [Projection.md](Projection.md). This note constructs a progression and proves an implication for **one** member of it. The outstanding existence problem is stated at the end.

## 1. Small places and the primes of the coefficient

Write $n=3^\delta n_0$, and let $E_0$ be the product of the primes among $17,41,97$ dividing $n$. Put $n_1=n_0/E_0$. Choose
$$
 b=2^7\,3^j\,7^{2[7\mid n]}\ell ,
$$
where $\ell>97$ is a prime outside $n$. Prescribe $\ell$ modulo $4$ to make $b/128$ equal to $1\bmod4$ for $n\equiv3\bmod8$, and $3\bmod4$ for $n\equiv7\bmod8$. In the other two odd classes either choice works. This is possible by Dirichlet's theorem. Require $a>3b$ and $a\equiv1\bmod4$. Set $a\equiv1\bmod\ell$. At $3$ use the following table with $g=G/3^e$.

| $n_0\bmod3$ | $\delta$ | $j$ | $e$ | prescription | $g\bmod3$ |
|---|---|---:|---:|---|---:|
| 1 | 0 | 2 | 1 | $a\equiv1\bmod3$ | 1 |
| 2 | 0 | 1 | 2 | $b\equiv3a\bmod27$ | 2 |
| 1 | 1 | 3 | 1 | $a\equiv b/27\bmod3$ | 1 |
| 2 | 1 | 1 | 1 | $b\equiv-3a\bmod9$ | 2 |

If $7\mid n$, prescribe an $a$-unit modulo $7$ such that $(b/49)/a$ is nonsquare there. For $p\mid E_0$ choose either root $k$ of $H(k,1)=0$ modulo $p$, and $a\equiv bk\bmod p$. At these three primes $2$ is a square but not a fourth power, and $p\equiv1\bmod8$. Hence $(k-1)^2=2$ and $k-1$ is nonsquare, so $V$ and $U_0$ are both nonsquares at $p$. Lift $a$ modulo $p^2$ so that
$$
 v_p(H)=1,\qquad nU_0/H\text{ is a square at }p. \tag{6}
$$
The derivative $2(a-b)$ is nonzero, so the unit $H/p$ can be chosen arbitrarily modulo $p$.

At every other prime $p\mid n$ outside $3,7$ choose $a\equiv bk\bmod p$ with
$$
 k(k^2-1)HGK\ne0,\qquad
 \chi_p(-GH)=\chi_p(KH)=1,\qquad \chi_p(VH)=-1, \tag{7}
$$
where the polynomials on the right are evaluated at $(k,1)$. These choices are possible. For $p\ge577$ apply the Weil bound for quadratic character sums to the expansion of the product $(1+\chi_p(-GH))(1+\chi_p(KH))(1-\chi_p(VH))$. Off the excluded roots the seven nonconstant terms reduce, by removing square factors, to characters of squarefree polynomials of degrees $4,4,3,4,3,3,7$. Indeed the factors $H,K,G,k-1$ are separable and pairwise coprime in these characteristics. The sum on the permitted residues is at least $p-21\sqrt p-72>0$, since at most nine residues are excluded and each reduced product has absolute value at most eight. For the smaller primes the direct check in [verify_projection.py](verify_projection.py) finds precisely $7,17,41,97$ without an ordinary residue among the primes at least $7$ coprime to $290$.

Finally put $\epsilon=(H/n_1)$, using the Jacobi symbol and empty value $1$. Require $a\equiv1\bmod8$ for $\epsilon=1$ and $a\equiv5\bmod8$ otherwise. All prescriptions are compatible by the Chinese remainder theorem. In particular $(a,b)=1$.

### Projected images and local solubility

At each $p\mid n$ the number $A$ has valuation one, $B$ has odd valuation and $A-B$ has odd valuation. The unit square class of $-B/n$ is nonsquare. In (7) this uses $-VG\sim VH$, at $E_0$ it uses $G=4a^2$ and $-1$ square, and at $7$ it uses $-3$ square and the chosen unit of $b/49$. At $3\mid n$ the two last rows of the table give $j+e$ even and $-(b/3^j)a g$ nonsquare. Thus the projections $B,-n$ of the two torsion points are independent, proving local bijectivity.

For the covering use
$$
 H u^2=-G z^2+4nU_0 D^2,\qquad H v^2=K z^2-4nV D^2.
$$
At (7) and at $7\mid n$ use $D=0,z=1$. At $p\mid E_0$ use $D=1,z=0$, since $nU_0/H$ and $-nV/H$ are squares by (6) and $-V/U_0$ is square. At $3\nmid n$ use $D=z=1$ in the first row and $D=0,z=1$ in the second. At $3\mid n$ use $z=1,u=0,D^2=g/(4n_0U_0)$, a square unit, and then $v^2$ is a square unit. At $\ell\mid b$ the local criterion for $b$ applies.

At $2$, $A\equiv n\bmod8$ and $B/128\equiv3na(b/128)\bmod8$. In each row below the displayed projected coordinates are independent and are realized by the two torsion points or by $X=5/4,-2,-6$ as indicated.
$$
\begin{array}{c|c}
 n\bmod8&\text{basis of projected local image}\\\hline
 1,5&B,-n,5\\
 3&B,-n,-2\\
 7&B,5,-6
\end{array}
$$
Indeed $X+A$ is square in the indicated additional pairs and $X+B\sim X$. In the last two rows $B/(-2)$ or $B/(-6)$ after removal of its even power of two has unit $3\bmod4$ by the choice of $b$. Local solubility at $2$ follows directly as in [SchinzelFibres.md](../conditional/SchinzelFibres.md). Put $D=1,z=2s,u=2x,v=2y$. The desired values of $x^2,y^2$ are congruent to $n-3s^2,s^2$ modulo $128$. Take $s=4,2$ for $n\equiv1,5$ respectively and $s^2=(n-16)/3,(n-4)/3$ for $n\equiv3,7$ respectively. These are nonzero squares for the two target expressions, each of valuation at most four, so the congruences preserve their square classes. The real place follows from $a>3b$.

## 2. The aggregate symbol identities

Write $h=H/E_0$. The values $a,P_+,M,K,g,h$ are positive, odd and prime to $3n\ell$. They satisfy
$$
 \left(\frac{nV}{K}\right)=
 \left(\frac{nU_0}{g}\right)=
 \left(\frac{-nU_0}{h}\right)=1,\qquad h\equiv1\bmod8. \tag{8}
$$
These are Jacobi symbols. In particular no primality is being assumed.

For $K$, $K\equiv1\bmod8$, $K\equiv1\bmod3$, and the characters at $n_1$ agree with $H$ by (7) and the prescription at $7$. At $E_0$ the value is $4b^2$. Hence $(n/K)=\epsilon$. Also $(b/K)=1$ from $K\equiv a^2\bmod b$ at odd primes of $b$, and $(M/K)=(K/M)=(2/M)=\epsilon$.

For $g$ one has $(-G/n_0)=\epsilon$ since $-G$ is square at $E_0$. If $e=2$ then $\delta=0$ and $g\equiv3\bmod8$, so $(n/g)=(-G/n_0)$. If $e=1$ then $g\equiv1\bmod8$ and
$$
 (n/g)=(-G/n_0)(n_0/3)(g/3)^\delta=\epsilon
$$
by the table. Further $(U_0/g)=(g/a)(g/P_+)=(2/P_+)=\epsilon$ because the two powers of $(3/\cdot)$ cancel as $a\equiv P_+\bmod12$.

At $h$, reciprocity and (6) give
$$
 (n/h)=(h/3)^\delta (h/n_1)(h/E_0)
 =(E_0/3)^\delta\epsilon(E_0/n_1)
 (-1)^{\omega(E_0)}(3^\delta n_1/E_0)
 =\epsilon(-1)^{\omega(E_0)} .
$$
Here $\omega$ counts distinct prime divisors. Also $(U_0/h)=(h/a)(h/P_+)=(2/P_+)(U_0/E_0)=\epsilon(-1)^{\omega(E_0)}$. This proves (8).

## 3. Auxiliary primes and the rank test

Let $\mathcal S=\{-1,2,\ell\}\cup\{3\}\cup\{p:p\mid n\}$, with no duplicates. Write $m=|\mathcal S|$. Choose $m-1$ distinct new primes $T_i>97$ for which $-n$ is square and the Legendre functionals on the $\mathcal S$-unit square classes form a basis of the annihilator of $\langle -n\rangle$. Each desired functional is realizable at arbitrarily large primes. Its values on $-1,2$ specify a class modulo $8$ and those on the odd primes specify nonzero residue characters there after accounting for reciprocity. Use CRT and Dirichlet. Choose one further distinct prime $T_*>97$ with $T_*\equiv5\bmod8$ and $-n$ square, for example imposing $T_*\equiv1\bmod n$. Avoid the fixed support in all choices.

Prescribe $a$ modulo the squares of these primes to force $v_{T_i}(a)=1$ and $v_{T_*}(P_+)=1$. The other linear and quadratic factors are units at the chosen prime, as follows by substituting $a=0$ or $a=-b$. This completes the progression.

**One-member criterion.** Suppose a member of this progression has the following properties.

1. Outside $T_i,T_*$ every prime dividing $aP_+K$ has $-n$ nonsquare. For every prime of odd multiplicity in $P_+$ require $-1$ square, and for every prime of odd multiplicity in $K$ require $nV$ square.
2. Each of $M,g,h$ has exactly one prime of odd multiplicity. At any other prime dividing $M$ or $g$ require $n$ nonsquare. At any other prime dividing $h$ require $-A$ nonsquare.

Then the covering is everywhere locally soluble and the Selmer dimension is three.

To see this, the three distinguished odd-multiplicity primes in $M,g,h$ pass the required local tests by $M\equiv1\bmod4$ and (8). For $h$ this uses $h\equiv1\bmod8$, $K\equiv4b^2\bmod h$ and (8). All other primes pass by the exact rules of [Projection.md](Projection.md) and Section 1. The set $I$ in that note is exactly the $m$ auxiliary primes. The basis $\mathcal B$ consists of $\mathcal S$ and the three new primes from $M,g,h$. Indeed $\ell\mid B$ to odd order, and at $3\nmid n$ the valuation of $B$ is odd. The squares removed from $M,g,h$ do not change any global square class.

Consequently a candidate $w$ is uniquely expressible as
$$
 w=C M^s g^t h^u,\qquad C\in\langle\mathcal S\rangle .
$$
The $T_i$ rows require $C(-b)^s3^{et}(-E_0)^u$ to be a square at each of them. By the choice of the functionals this is equivalent to
$$
 w=(-n)^x(-V)^sG^t(-H)^u .
$$
At $T_*$, substitution of $a=-b$ gives $-V=2b^2,\ G=2b^2,\ -H=-2b^2$. As $-1$ is square and $2$ nonsquare, the last row requires $s+t+u=0$. Thus $\dim\ker R=3$ and $R$ has full row rank. The projected classes in (4) are independent since $g,h$ each have a distinct odd-multiplicity prime outside the fixed support and $-n$ is nonsquare. The criterion in [Projection.md](Projection.md) proves the assertion.

## 4. Exact remaining issue

There is no upper bound in this criterion on the number of distinct prime factors of $a,P_+,K$, and there is no cross-symbol requirement between such factors. The sign and multiplicity restrictions are substantial. In particular the Jacobi product at $K$ alone cannot guarantee the individual conditions at its odd-multiplicity primes.

For comparison, the progression and these conditions are consistent under Schinzel's hypothesis H. Here is a direct check. For each of $a,P_+,K$ whose aggregate character $(-n/\cdot)$ is $+1$, insert one fixed prime divisor of character $-1$ to the first power, in addition to the preceding auxiliaries. These aggregate signs are fixed by the progression using reciprocity. For $a,P_+$ choose new primes $q\equiv1\bmod8$ with $(n/q)=-1$. For $K$ choose $q\equiv3\bmod8$ with $(n/q)=1$ and prescribe $(a-b)/b$ to be the square root of $-2$ which is itself a square modulo $q$. One of the two roots is square because $-1$ is nonsquare. This gives $(nV/q)=1$. Each prime can be chosen away from the previous support by CRT and Dirichlet, and each divisibility lifted to exact order one. All other factors are units there.

Now request prime values of $a,P_+,K$ after removing these fixed factors and the designated $T_i,T_*$, together with prime $M,g,h$. The three remaining prime characters are $-1$ by construction, and the individual requirements at $P_+,K$ follow from their aggregate symbols and the chosen fixed divisors. The six polynomials in the progression parameter are irreducible with distinct roots, positive eventually, and have no common fixed prime divisor of their product. At the fixed modulus primes every quotient is a unit by construction. Elsewhere at most nine residues are excluded, with at most three at $5$ and five at $7$. This proves the conditional consistency claim.

An unconditional construction of even one member meeting the two numbered conditions for every $n$ is missing. The projected pairing is unconditional, but the one-member criterion has not eliminated the prime-distribution problem. The inference from dimension three to a rational point uses the external low-corank BSD input described in [Projection.md](Projection.md).
