# Solvable coefficients with arbitrarily many prescribed prime factors

Let $\mathcal P$ be the set of primes satisfying
$$
 p\equiv11\pmod{24},\qquad \left(\frac p{17}\right)=-1 .
$$
It contains all primes $p\equiv11\pmod{408}$. For $p\nmid t$ write $[t]_p\in\mathbf F_2$ for the bit that is zero on squares and one on nonsquares modulo $p$.

**Theorem.** Let $p_1,\ldots,p_r$ be distinct members of $\mathcal P$, with $r$ odd, and put $n=\prod_i p_i$. Define the matrix $L$ over $\mathbf F_2$ by
$$
 L_{ij}=[p_j]_{p_i}\quad(i\ne j),\qquad L_{ii}=\sum_{j\ne i}L_{ij}.
$$
For the elliptic curve and covering class
$$
 E_n:\ Y^2=X(X+72n)(X+68n),\qquad
 m=(-6,6n,-n)
$$
the class $m$ belongs to the full $2$-Selmer group and
$$
 \boxed{\ \dim_{\mathbf F_2}\operatorname{Sel}_2(E_n/\mathbf Q)
             =3+2(r-1-\operatorname{rank}L)\ }.                       \tag{1}
$$
If $\operatorname{rank} L=r-1$, the equation
$$
                         A^4+B^4+C^4=2n^2D^4,\qquad D\ne0           \tag{2}
$$
has an integral solution, using the low-corank theorem specified below. For every positive odd $r$ there are infinitely many such $n$, with all their prime factors exceeding any prescribed bound. One can even require $p_i\equiv11\pmod{408}$ for all $i$.

Every such $n$ is square-free and coprime to $290$. It is $2$ modulo $3$ and so is not $3a^2+b^2$ for any integers $a,b$. By taking the primes large it lies beyond $1000$.

## 1. The slope and the Kummer convention

Use the first two components of the triple of square classes $(X,X+72n,X+68n)$, whose product is a square. At a root the vanishing factor is replaced by the derivative of the cubic there, and at infinity all three entries are trivial. The third class is determined by the first two. The displayed triple $m$ is equivalent to $(-24,24n,-4n)$.

At slope $k=3$ the required projective curve is
$$
                z^2=u^2+6v^2,\qquad 4nD^2=3u^2+17v^2.              \tag{3}
$$
Indeed, with $X=-24(2nD)^2$ one has
$$
           X+72nz^2=24n v^2,\qquad X+68nz^2=-4n u^2 .
$$
The latter two equations and (3) are equivalent by subtraction and substitution. Thus (3) is precisely the diagonal $2$-cover of class $m$ in these Kummer coordinates. See the [general derivation](selmer1019.md) for the projective interpretation, including the roots and infinity. If (3) has a rational point, then $D\ne0$ by the second equation and positivity. Setting $A=(u+v)/2,\ B=(u-v)/2,\ C=z$ gives (2) over $\mathbf Q$, and common scaling gives integral coordinates.

The restriction to odd $r$ matters for this slope. For even $r$ one has $n\equiv1\pmod3$. Reduction of $4nD^2=3u^2+17v^2$ modulo $3$ forces $D,v$ to be multiples of $3$, and then so are $u$ and $z$. This excludes a primitive $3$-adic point on (3).

## 2. The base calculation at $n=11$

For a finite prime $q$, the order of the local Kummer image is $4$ for odd $q$ and $8$ for $q=2$, since all the $2$-torsion is rational. Indeed an open finite-index subgroup of $E_n(\mathbf Q_q)$ is isomorphic to $\mathbf Z_q$. Comparing the kernel and cokernel of multiplication by two on this subgroup and the finite quotient gives the order $|E_n(\mathbf Q_q)[2]|\cdot|\mathbf Z_q/2\mathbf Z_q|$. The real image has order two by the two real components.

Away from $2,3,17$ and the prime divisors of $n$, the three roots are integral and distinct modulo $q$, and the image consists exactly of all pairs of unit classes. If $X$ has negative valuation, the three factors have that same valuation, necessarily even by their product. At integral $X$ at most one factor is a nonunit and its valuation must be even. At a root the derivative used in its place is a unit. The four unit pairs therefore contain the whole local image, and the orders are equal. This justifies using only signed square-free representatives supported on the listed primes.

Here is a reproducible calculation in a small vector space. At an odd prime $q$ encode a class $t=q^j u$ by $(j\bmod 2)+2[u]_q$. At $2$ use the code $(j\bmod2)+2e+4f$ where the odd unit $u$ is $(-1)^e5^f$ modulo $8$. At infinity use the sign bit, one for a negative number. Addition of codes means bitwise exclusive-or. For $n=11$ the two positive shifts are $792$ and $748$.

| Place | Witness $X$ coordinates | Local image generators as pairs of codes | Code of $m$ |
|---|---|---|---|
| $\infty$ | $-792$ | $(1,0)$ | $(1,0)$ |
| $2$ | $0,-792,5$ | $(1,7),(5,1),(4,4)$ | $(5,1)$ |
| $3$ | $-792,3$ | $(2,2),(1,1)$ | $(1,1)$ |
| $11$ | $0,-792$ | $(0,3),(1,2)$ | $(0,3)$ |
| $17$ | $0,-792$ | $(1,2),(2,0)$ | $(2,0)$ |

The witness triples have square product in the indicated local fields. Each row has the requisite number of independent generators. Testing the $32^2$ pairs supported on $-1,2,3,11,17$ against these five subgroups gives exactly
$$
 \begin{array}{rrrr}
 (1,1)&(34,22)&(33,33)&(1122,6)\\
 (-6,66)&(-22,2)&(-51,3)&(-187,11).
 \end{array}
$$
This finite enumeration, including every witness and its local square condition, is in [verify_composite.py](verify_composite.py). Thus the base dimension is three and $m$ is locally soluble everywhere.

## 3. The linear equations at the varying primes

Write a general candidate class as
$$
 \left(\alpha\prod_{i=1}^r p_i^{x_i},\
       \beta \prod_{i=1}^r p_i^{y_i}\right)
$$
where $\alpha,\beta$ are signed square-free representatives supported on $2,3,17$ and $x,y\in\mathbf F_2^r$. This expression is unique. Quadratic reciprocity and the defining conditions on $\mathcal P$ give, for every $p_i$,
$$
 [-1]_{p_i}=1,\qquad [2]_{p_i}=1,\qquad [3]_{p_i}=0,\qquad
 [17]_{p_i}=1 .
$$
In particular $[\alpha]_{p_i}$ and $[\beta]_{p_i}$ are independent of $i$. Denote them by $c$ and $d$.

At $p_i$ the two Kummer images of the points with $X=0,-72n$ are
$$
          (34,2n)\sim(1,2n),\qquad (-2n,2)\sim(n,2)
$$
in local square classes. Their valuation patterns $(0,1),(1,0)$ show that they span the whole local image. Membership of the candidate at $p_i$ therefore requires the local pair to equal $(1,2n)^{y_i}(n,2)^{x_i}$. Equating the two unit bits gives
$$
 \begin{aligned}
 c+\sum_{j\ne i}L_{ij}x_j&=x_i\sum_{j\ne i}L_{ij},\\
 d+\sum_{j\ne i}L_{ij}y_j&=x_i+y_i\left(1+\sum_{j\ne i}L_{ij}\right).
 \end{aligned}
$$
Conversely these equalities suffice, as the valuations already match. With $\mathbf 1$ denoting the all-ones column, the full system at these primes is
$$
                   Lx=c\mathbf1,\qquad (L+I)y=x+d\mathbf1.           \tag{4}
$$

## 4. Splitting off the constant block

Each $p_i$ is $3$ modulo $4$. Thus $L_{ij}+L_{ji}=1$ for $i\ne j$ by quadratic reciprocity. In matrix notation,
$$
             L\mathbf1=0,\qquad L+L^\mathsf T=I+J,
             \qquad J=\mathbf1\mathbf1^\mathsf T .
$$
Since $r$ is odd, $(I+J)\mathbf1=0$, whence also $\mathbf1^\mathsf T L=0$. The constant line and $V=\mathbf1^\perp$ are complementary invariant subspaces, and the dot product on $V$ is nondegenerate. Write
$$
                x=\xi\mathbf1+x',\qquad y=\eta\mathbf1+y',
                \qquad x',y'\in V .
$$
The constant part of (4) reads $c=0,\ \eta=\xi+d$. This is exactly (4) for the one-prime base case $p_1=11$.

At each of $2,3,17,\infty$, every $p_i$ has the same square class as $11$. Thus $n/11$ is a square there, since $r$ is odd. The local change of variables $X\mapsto (n/11)X,\ Y\mapsto(n/11)^{3/2}Y$ from $E_{11}$ to $E_n$ preserves the Kummer square classes. The local class of the candidate above is exactly that of $(\alpha\,11^\xi,\beta\,11^\eta)$, since $x'$ and $y'$ have even coordinate sums. All remaining local conditions therefore act only on the constant block and agree with the base case. Together with the constant equations at the $p_i$ they contribute exactly three dimensions. In particular $m=(-6,6n)$ in the first two coordinates is obtained from the base class $(-6,66)$ with $x'=y'=0$.

On $V$ the equations are $Lx'=0,\ (L+I)y'=x'$. Since $(L+I)x'=x'$ on $\ker L$, all their solutions are given independently by
$$
         x'\in\ker(L|_V),\qquad y'=x'+v',\quad v'\in\ker(L^\mathsf T|_V),
$$
using $L+I=L^\mathsf T$ on $V$. Both kernels have dimension $r-1-\operatorname{rank} L$, because the constant line is annihilated and the complementary space is invariant. This proves (1).

## 5. Full-rank matrices for all odd sizes

Set $r=2h+1$ and number the indices cyclically modulo $r$. Prescribe
$$
      L_{ij}=1\quad\Longleftrightarrow\quad j-i\bmod r\in\{1,\ldots,h\}
      \qquad(i\ne j)
$$
and fill the diagonal by the row sum of the off-diagonal entries. This has the required reciprocity symmetry. The resulting matrix acts by the polynomial
$$
             F(t)=(h\bmod2)+t+t^2+\cdots+t^h
$$
in a cyclic shift. For $r=1$ the zero matrix has the desired rank zero. Otherwise $t^r-1$ has distinct roots in characteristic two, and $F(1)=0$. For an $r$-th root $\zeta\ne1$, vanishing of $F(\zeta)$ would imply $\zeta^h=1$ if $h$ is even, or $\zeta^{h+1}=1$ if $h$ is odd, by the geometric sum. Both $h$ and $h+1$ are coprime to $2h+1$, giving a contradiction. Thus the kernel is precisely the constant line.

Realize the matrix one prime at a time. For $p_j$ prescribe $11$ modulo $408$ and, for each previously chosen $p_i$, any nonzero residue whose Legendre bit is $L_{ij}$. The moduli are pairwise coprime and the combined residue is a unit. The Chinese remainder theorem and Dirichlet's theorem give infinitely many prime choices, in particular choices larger than any prescribed bound and all preceding primes. Quadratic reciprocity forces the opposite entries $L_{ji}$ as desired. This constructs infinitely many examples for every odd $r$.

## 6. Passing from the Selmer result to an integral solution

When $\operatorname{rank} L=r-1$, the dimension in (1) is three. The curve has two independent rational points of order two. Thus
$$
          \dim_{\mathbf F_2}\operatorname{Sel}_2(E_n)
                    -\dim_{\mathbf F_2}E_n(\mathbf Q)[2]=1 .
$$
By [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii), arXiv:2612.02859v1, p. 6](https://arxiv.org/pdf/2612.02859#page=6), the $2$-torsion of the Tate–Shafarevich group vanishes and the Mordell–Weil rank is one. Thus the Selmer class $m$ is a rational Kummer image. This proves the claim for (3) and hence for (2).

The external input of that corollary is the [low-corank preprint, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/01-introduction.tex#L54-L71), also stated for the [rational-two-torsion case](https://github.com/openai/math/blob/main/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/build/sections/introduction.tex#L13-L37). It applies to the ordinary Selmer conditions, including the real place, without a restriction on reduction at two. The exact Selmer dimension calculation and the prime construction above do not depend on that preprint. Its use to infer rational points is a mathematical citation, not an assertion that the analytic proof has been independently formalized.

## Checks and limits

For example, $11\cdot107\cdot419=493163$ has dimension three. Replacing $419$ by $131$ gives $154187$ and dimension five. The local prime conditions alone therefore do not force the minimal dimension. The script checks the base case by exhaustive enumeration, every reciprocity pattern of sizes $1,3,5$, the cyclic construction through size $101$, and direct local Selmer matrices at explicit cyclic and transitive examples for $r=1,3,5,7,9,11$. The argument in Sections 3–5 proves the formula and the construction for all odd sizes.

Neither an excess in (1) nor the obstruction at $3$ for even $r$ is a counterexample to the original question. The first means that this rank-one argument does not suffice. The second concerns the single slope $3$. The theorem provides a family with unbounded numbers of prime factors, not all square-free coefficients coprime to $290$.
