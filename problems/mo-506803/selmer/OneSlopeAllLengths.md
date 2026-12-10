# One fixed everywhere locally soluble fibre for every product length

Fix $R=233$ and the slope $(a,b)=(-33,20)$. Let $\mathcal P$ consist of the primes $p$ satisfying
$$
 p\equiv1\bmod8,\qquad
 (p/3)=(p/5)=-1,\qquad
 (p/q)=1 \quad(q=7,11,13,41,53,233,401,2347).
$$
This set has prime density $1/4096$ by CRT and the prime number theorem in arithmetic progressions. It contains 113. Every $p\in\mathcal P$ is $2\bmod3$.

**Theorem.** For every $r\ge0$ and **every** choice of $r$ distinct primes $p_1,\ldots,p_r\in\mathcal P$, the original Nakao covering with coefficient
$$ n=233\prod_{i=1}^r p_i $$
is everywhere locally soluble at slope $-33/20$. Thus this whole family has zero failed places on the same fibre parameter. All its members are admissible and lie outside the family $3u^2+v^2$, since 233 occurs to odd order and $(-3/233)=-1$.

For $i\ne j$ set $L_{ij}=[p_j]_{p_i}$, the nonsquare bit. Put $L_{ii}=\sum_{j\ne i}L_{ij}$ in $\mathbb F_2$, and $D=I+L$. The exact dimension of the full $2$-Selmer group of the fibre Jacobian is
$$
             3+\dim_{\mathbb F_2}\ker(D^2).
$$
In particular if $\det D=1$ then the **original quartic** $x^4+y^4+z^4=2n^2w^4$ has an integer solution with $w\ne0$, by [Colliot-Thélène–Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6). This invokes the low-corank BSD theorem cited there. For $r=0,1,2$ the determinant condition holds for all the choices.

One can fix an infinite sequence of primes in $\mathcal P$ in advance such that **every finite subproduct** multiplied by 233 satisfies the original equation, through the same slope. At each step impose quadratic-residue conditions at all earlier primes and choose a new prime by Dirichlet. Reciprocity makes the conditions symmetric since all are $1\bmod4$. Then $L=0$ for every finite subsequence. This selection is unnecessary for the everywhere-local assertion in the theorem.

## Descent at the old places

Write $U=a(a+b)=429,\ V=b(a-b)=-1060,\ H=a^2-2ab-b^2=2009,\ K=3609,\ G=2347$. Set $A_0=UK,\ B_0=VG$, so $A_0-B_0=H^2$. The curve and target class are
$$
 E_n:\ Y^2=X(X+nA_0)(X+nB_0),\qquad m_n=(-UV,nUH).
$$
The standard coordinates record $X$ and $X+nA_0$ modulo squares, with the derivative filling a zero factor. Their covering equations specialize to the two quadrics of the original fibre, as in [the complete descent formula](../density/README.md). A rational point of this covering gives rational coordinates on the original quartic. Clearing denominators gives an integral solution, and positivity over the reals forces its final coordinate nonzero.

At the fixed primes $S=\{2,3,5,7,11,13,41,53,233,401,2347\}$ and the real place each $p_i$ has the same local square class as $q=113$. At every other good odd prime away from the $p_i$, the full local Kummer image consists of unit pairs. The square-class support of a global Selmer element is therefore contained in $-1,S,p_1,\ldots,p_r$.

The [standalone finite calculation](verify_semigroup.py) verifies dimension 3 and membership of the specified target both for $n=233$ and for $n=233\cdot113=26329$. In the first calculation the local linear equations on 24 bits have rank 21. In the second their rank is 23 on 26 bits. Each full local image is certified by actual $p$-adic point abscissae and the known image dimension (3 at 2, 2 at odd finite places, 1 at the real place). No enumeration of Mordell–Weil generators is used.

## Descent at the varying primes

Write a general pair in the form
$$
 \left(\alpha\prod p_i^{x_i},\ \beta\prod p_i^{y_i}\right)
$$
with $\alpha,\beta$ supported only on the old signed generators. Reciprocity gives $[\alpha]_{p_i}=[\alpha]_q$ and the same identity for $\beta$. At each $p_i$ the root images
$$
 (A_0B_0,nA_0),\qquad (-nA_0,A_0(A_0-B_0))
$$
are a basis of the local Kummer image because their valuation vectors are $(0,1)$ and $(1,0)$. The unit bits of $RA_0,RB_0,RH^2$ at $p_i$ are $(1,1,0)$, as is checked already at $q$. In particular $[R]_{p_i}=0$ and $[-1]_{p_i}=0$. Equating the remaining two unit bits with the two root generators to exponents $y_i,x_i$ yields exactly
$$
       Dx=[\alpha]_q\mathbf1,\qquad Dy+x=[\beta]_q\mathbf1.            \tag{1}
$$
For example the unit part of $nA_0$ at $p_i$ has bit $1+\sum_{j\ne i}L_{ij}$, and $A_0(A_0-B_0)$ has bit 1. This computation includes the case in which a selected $p_i$ equals $q$.

Because $L$ is symmetric with zero row sum, $D\mathbf1=\mathbf1$ and $\mathbf1^\top D=\mathbf1^\top$. A particular solution of (1) has all entries constant,
$$
 x_0=[\alpha]_q\mathbf1,\qquad y_0=([\alpha]_q+[\beta]_q)\mathbf1 .
$$
All further solutions are $(x_0+Dv,y_0+v)$ with $v\in\ker(D^2)$. Both $v$ and $Dv$ have even coordinate sum. Their corresponding products of new primes are therefore squares at every old place and impose no additional conditions there.

For even $r$, the contributions of the two constant vectors are squares at the old places, and $n/R$ is locally square at those places. The admissible $(\alpha,\beta)$ therefore correspond exactly to $\operatorname{Sel}_2(E_R)$. For odd $r$, the local contributions of the constant vectors are respectively the powers of $q$ they would supply on the one-prime curve. Its local equations at $q$ determine its two exponents uniquely from $\alpha,\beta$ by (1) with $r=1$. The admissible pairs therefore correspond exactly to $\operatorname{Sel}_2(E_{Rq})$. The square scaling of $X$ for locally square-related twists preserves both Kummer coordinates, also at the roots. This proves the dimension formula, including the empty case by the first certificate.

The target has $\alpha=-UV,\ \beta=RUH$ and new exponents $(x,y)=(0,\mathbf1)$. Its two symbol bits are $0,1$, respectively, so it satisfies (1) on any graph. It agrees at the old places with the certified target on the curve of the appropriate parity. This proves everywhere local solubility for every tuple.

## How often the determinant test passes among sign patterns

For a fixed $r$, each choice of the $\binom r2$ independent pair signs occurs by CRT and Dirichlet, also with any lower bound on the primes at each step. In the uniform space of these sign patterns, the exact fraction passing the rational-point certificate is
$$
 \prod_{j=1}^{\lfloor(r-1)/2\rfloor}(1-2^{1-2j})\qquad(r\ge1),
$$
with value 1 for $r=0$. In particular it exceeds $0.419$ for every $r$. This is a fraction of the finite sign space. The same fraction holds with successive prime-density limits by Dirichlet at each fixed prefix.

Indeed $D$ ranges over all symmetric $r\times r$ binary matrices whose row sums are one. In odd dimension, take a basis consisting of $\mathbf1$ and its ordinary orthogonal complement. The bilinear form of $D$ is 1 on the first line and is an arbitrary symmetric form of size $r-1$ on the complement. In even dimension, $\mathbf1$ is self-orthogonal; complete it by an element of odd weight and $r-2$ remaining even-weight basis vectors. The first row and column in this basis have just the one off-diagonal entry against the odd vector. The determinant equals the determinant of the unrestricted symmetric $(r-2)\times(r-2)$ block. These basis changes are bijections on the respective spaces of forms.

For completeness, the probability $P_s$ that a uniform symmetric matrix of size $s$ is invertible satisfies $P_0=1,P_1=1/2$ and
$$
 P_s=\tfrac12 P_{s-1}+\tfrac12(1-2^{1-s})P_{s-2}.
$$
Condition on the first diagonal entry. A 1 permits a size-one pivot. A 0 requires a nonzero off-diagonal first row, and then a size-two pivot leaves a uniform smaller symmetric block. This gives $P_{2k}=P_{2k-1}=\prod_{j=1}^k(1-2^{1-2j})$, as asserted. A rigorous decimal lower bound follows by multiplying the first five factors and using $\prod_{j\ge6}(1-2^{1-2j})\ge1-\sum_{j\ge6}2^{1-2j}=1-1/1536$.
