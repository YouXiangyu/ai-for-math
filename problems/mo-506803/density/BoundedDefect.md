# At most nineteen additional local primes for every fixed coefficient

Fix any positive squarefree $n>1$ prime to $290$ and any bound $B_0$. The argument below is unconditional, with the squarefree almost-prime theorem of Booker and Browning as an input. It bounds the size of the remaining finite-dimensional problem for each slope. It does not prove that one of these slopes has all the required signs.

**Theorem.** There exist infinitely many primitive slopes $a>3b>0$ with the following properties.

1. The distinguished two-covering is locally soluble at infinity, at every prime up to $B_0$, and at every prime of $n$. The remaining local solubility question for each slope is decided by checking at most $19$ explicitly identifiable further primes. The omitted primes in those groups are determined by reciprocity.
2. Independently of how those checks turn out, the Jacobian has $2$-Selmer dimension at most $22$.
3. If the covering is everywhere locally soluble, the excess of the dimension over three is given by a rectangular rank computation and an alternating form, with a combined remaining dimension at most $19$. Neither success of the local tests nor vanishing of the excess is asserted.

The number $19$ bounds the number of further primes one has to **test**. It does not bound the largest such prime or the number of failed places if some tests fail. The slopes depend on $n$ and $B_0$.

## 1. The fixed progression

Use [Progression.md, Sections 1–3](Progression.md), including the local choices at the primes $3,7,17,41,97$ when applicable. To avoid conflict with the cutoff, keep $A,B$ for the coefficients of the Jacobian as in [Projection.md](Projection.md). In the notation of those notes,
$$
 \begin{gathered}
 P_+=a+b,\quad M=a-b,\quad U_0=aP_+,\quad V=bM,\quad
 H=M^2-2b^2,\quad K=M^2+2b^2,\quad G=P_+^2+2a^2,\\
 A=nU_0K,\quad B=nVG,\quad A-B=nH^2,\qquad
 h=H/E_0,\quad g=G/3^e,\quad E_0=\prod_{\substack{p\mid n\\p\in\{17,41,97\}}}p .
 \end{gathered}
$$
The fixed denominator is $b=128\cdot3^j 7^{2[7\mid n]}\ell$. Let
$$
 \mathcal S=\{-1,2,3,\ell\}\cup\{p:p\mid n\},\qquad m=|\mathcal S|.
$$
There are $m-1$ distinct fixed primes $T_i$ dividing $a$ to order one, with $-n$ square there. Their Legendre rows on $\mathcal S$ form a basis of the annihilator of the class $-n$. There is one further fixed prime $T_*\equiv5\bmod8$ dividing $P_+$ to order one, also with $-n$ square. Take the new primes larger than $B_0$ if necessary. These prescriptions involve only fixed primes, before any variable factor has been produced.

We recall the consequences used below. The projection $w=c/d$ is an isomorphism from the local Kummer image onto the local square-class group at every prime dividing $2n$. The covering is locally soluble at these primes and at $3,\ell$ even if they are outside $2n$. The following identities are for the **whole values**, without any primality hypothesis:
$$
 P_+\equiv M\equiv1\bmod4,\qquad h\equiv1\bmod8,\qquad
 (nV/K)=(nU_0/g)=(-nU_0/h)=1. \tag{1}
$$
The primes $T_i,T_*$ do not cause a local failure by the local rules at $a,P_+$.

## 2. Ensuring three factors do not add rows

For $L$ equal to each of $a,P_+,K$ the Jacobi sign $(-n/L)$ is fixed by the progression, since $L$ is odd and prime to $n$ and its residues at $8$ and the primes of $n$ are fixed. If this sign is $+1$, prescribe one additional prime divisor $q_L$ of $L$ to exact order one with $(-n/q_L)=-1$. If it is $-1$, do nothing for this $L$. The new primes are distinct, larger than $\max(97,B_0)$, and outside all earlier supports.

For $a,P_+$ choose $q_L\equiv1\bmod8$ with $(n/q_L)=-1$, available by CRT and Dirichlet since $n>1$ is odd and squarefree. This also ensures $-1$ square on the $P_+$ side. For $K$ choose $q_K\equiv3\bmod8$ with $(n/q_K)=1$, again by CRT and Dirichlet. Of the two square roots of $-2$ at $q_K$, exactly one is a square, since $-1$ is nonsquare. Take $(a-b)/b$ equal to that root. Then $(nV/q_K)=1$. The root is simple and can be lifted to exact valuation one. Evaluating the other forms at these roots, or using their pairwise resultants, shows that no other form vanishes there. These new primes all pass their individual local tests.

Write $L_a,L_P,L_K$ for the products of the fixed divisors of $a,P_+,K$, respectively, including the $T_i,T_*$ and the additional divisors just specified. Then
$$
 \alpha=a/L_a,\qquad \pi=P_+/L_P,\qquad \kappa=K/L_K
 \quad\text{satisfy}\quad
 (-n/\alpha)=(-n/\pi)=(-n/\kappa)=-1 . \tag{2}
$$
None of the fixed divisors was chosen in response to an unknown residual prime. Impose avoidance of every remaining prime up to $B_0$ on the six factors $\alpha,\pi,M,h,\kappa,g$. This is possible because at any such prime outside the fixed support there are at most nine forbidden residues, at most three at $5$ and at most five at $7$. At a prime of $b$ the old choices already cover the required exclusions.

## 3. A genuine almost-prime input

Write the resulting progression as $a=a_0+D t$ with $a_0>3b$ and $D>0$. Use the product
$$
 \mathcal F(t)=\alpha\,\pi\,M\,h\,\kappa\,g. \tag{3}
$$
It belongs to $\mathbf Z[t]$. The linear terms and the irreducible quadratic terms after division by their fixed constants are pairwise nonassociate, since the original linear roots are distinct, the quadratic discriminants are $8b^2,-8b^2,-8b^2$, and the quadratics have no common root. Every prime of the progression modulus gives units for all six quotients by the exact valuations and the fixed congruences. At any prime not dividing this modulus the nine-root estimate and the smaller-prime checks just given supply a residue with $\mathcal F(t)$ nonzero. Thus the polynomial is primitive and squarefree over $\mathbf Q$, has no fixed prime divisor, has degree nine and exactly six irreducible factors, each of degree at most two.

By [Booker–Browning, Theorem 1.1 and Table 1, page 2](https://arxiv.org/pdf/1511.00601#page=2), the entry for degree $9$ and six irreducible factors is $25$. There are infinitely many $t>0$ for which $\mathcal F(t)$ is squarefree and $\omega(\mathcal F(t))\le25$. All six values tend to positive infinity, so delete the finitely many cases where any is at most one. On the retained slopes the six factors are pairwise coprime, each squarefree. Put
$$
 e_{\rm mov}=\sum_{L\in\{\alpha,\pi,M,h,\kappa,g\}}(\omega(L)-1)
 =\omega(\mathcal F)-6\le19 . \tag{4}
$$
Here $\omega$ counts distinct primes. All primes of $\mathcal F$ are beyond the cutoff and outside the prescribed support. No simultaneous-prime conjecture was used.

## 4. Remaining tests for the covering

Every prime dividing $\alpha$ passes by the local rule at $a$. For each of the five other values choose any one of its prime divisors as a last prime. Test all its other prime divisors according to the table.

| value | squares required at each tested prime |
|---|---|
| $\pi$ | $-1$ |
| $M$ | $-1$ |
| $\kappa$ | $nV$ |
| $g$ | $nU_0$ |
| $h$ | both $-1$ and $-nU_0$ |

These are exactly the tests in [Projection.md](Projection.md) at valuation one. In particular the test at $h$ is a pair of signs at a single prime. On each line the product of **each** required sign over all the prime factors is positive by (1) and the individual checks for removed primes. Thus passing all the tests other than the last forces every last test to pass. A failure already answers the local-solubility question negatively for this slope. The number of further primes tested is at most $e_{\rm mov}$, by (4). The argument does not require knowing which prime in a group is its largest.

## 5. Dimension bound even if a test fails

Use the sets $I,J,N$ and matrix $R$ of [Projection.md, equation (5)](Projection.md). In particular $N$ contains only those primes of $H$ outside $2n$ at which $-A$ is square. For clarity set
$$
 a_1=\omega(\alpha)+\omega(\pi)+\omega(\kappa),\qquad
 b_1=\omega(M)+\omega(g)+\omega(h).
$$

The $m$ fixed $T$-rows lie in $I$. Any additional fixed divisor introduced in Section 2 has $-n$ nonsquare and lies outside $I$. By (2) at least one prime in each of $\alpha,\pi,\kappa$ also lies outside $I$. Consequently $|I|\le m+a_1-3$.

The column basis $\mathcal B=\{-1,2\}\cup\{p:p\mid n\}\cup J\cup N$ contains all of $\mathcal S$. To see this, $\ell$ divides $B$ to order one. If $3\nmid n$, both applicable rows of the progression table have $j+e=3$, so $v_3(B)=3$. If $3\mid n$ the prime is already in the coefficient support, as is $7$ whenever $7\mid b$. At all primes of $n$ the local projection was checked separately. In particular no assertion about the $B$-side rule outside $n$ is made at a prime of $n$ with an even valuation of $B/n$.

All remaining $J$ columns are exactly the primes of $M,g$. At any prime of $g$ outside the prescribed support, $v_p(B)=1$, regardless of the covering sign $(nU_0/p)$. Its projected local image is full even if that covering sign fails. Indeed, in the $B$-side rule $\nu(d)=0$ and $d\sim n^{\nu(c)}$, so every $w$ occurs by taking $d\sim n^{\nu(w)}$ and $c=wd$. More generally at a $B$-side prime outside $2n$ with even positive valuation and $n$ nonsquare, the projected image is only the unit subgroup and that prime would **not** add a column. If $n$ is square the image is full for either parity. The remaining $N$ columns form a subset of the prime factors of $h$, because $H=E_0h$ and $E_0\mid n$. In particular
$$
 |\mathcal B|\le m+b_1 .
$$
This upper bound needs no success assumption at the primes of $g$ or $h$.

The $m-1$ fixed rows $T_i$ are independent on $\mathcal S$. The column combination representing the whole $G=3^e g$ is available in $\mathcal B$ by the preceding paragraph. At every $T_i$ it has bit zero since $G=b^2$ at $a=0$. At $T_*$ its bit is one since $G=2b^2$ at $a=-b$ and $T_*\equiv5\bmod8$. Thus the full $m$ rows are independent. Using the unconditional projected dimension identity and dropping the nonnegative alternating rank gives
$$
 \dim\operatorname{Sel}_2(E)
 \le |I|+|\mathcal B|-2m
 \le a_1+b_1-3=3+e_{\rm mov}\le22. \tag{5}
$$

## 6. Exact residual problem if all local tests pass

Now suppose the covering is everywhere locally soluble. Every prime in $h$ contributes to $N$ by Section 4, so $|\mathcal B|=m+b_1$. Define
$$
 i=|I|-m,\qquad j'=b_1-3,\qquad t'=\operatorname{rank}R-m .
$$
Then $0\le i\le a_1-3$, $j'\ge0$, and $i+j'\le e_{\rm mov}$. The three projected distinguished vectors $B,-n,-nVH$ are independent, as is seen successively at a prime of $g$, a prime of $h$, and using $-n$ nonsquare. They lie in the radical of the projected alternating form $\beta$. Hence $0\le t'\le\min(i,j')$, the projection kernel has dimension $i-t'$, and $\beta$ descends to a form $\bar\beta$ on a space of dimension $j'-t'$ after quotienting by the three distinguished vectors. The exact identity is
$$
 \dim\operatorname{Sel}_2(E)-3=(i-t')+
 \big(j'-t'-\operatorname{rank}\bar\beta\big). \tag{6}
$$
Thus the dimension is three precisely when $t'=i$ and $\bar\beta$ is nonsingular. In particular $i\le j'$ and $j'-i$ must be even. Large $n$ does not enlarge the residual dimension bound $19$. The fixed rows used to remove its support do depend on $n$.

A slope meeting all these conditions gives a point on the quartic by [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), using the low-corank BSD input there. The almost-prime theorem gives no assertion about the individual signs or the alternating rank in (6). No proof is given that a successful slope exists for every fixed $n$.
