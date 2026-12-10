# The maximum prime density of everywhere locally soluble fibres on one slope

Take the Nakao pencil of $A^4+B^4+C^4=2n^2D^4$. Among positive prime coefficients $n$, the largest density of everywhere locally soluble fibres attainable on a single fixed smooth rational slope is **$1/4$**. The slope $-137/120$ attains it. Moreover its two defining prime conditions work for squarefree products of **arbitrary** length.

## An exact multiplicative class

Let $S=\{2,3,5,7,17,29,137,193,257,467,94849\}$. For every positive squarefree $n$ with $(n,\prod_{p\in S}p)=1$,
$$
 C_{n,-137/120}(\mathbb Q_v)\ne\varnothing\ \text{for every place }v
 \quad\Longleftrightarrow\quad
 (p/467)=(p/94849)=1\quad\text{for every }p\mid n.              \tag{1}
$$
The allowed prime set has density $1/4$ by Dirichlet's theorem. Its subset sharing the condition $p\equiv2\bmod3$ has absolute prime density $1/8$. Every squarefree product of the latter primes satisfies (1), and every nonempty product lies outside $3u^2+v^2$. The statement concerns the original fibre's local points; [a narrower all-length family](AllSubsetProducts.md) also has a Selmer dimension formula and rational-point certificates.

At the chosen slope write $P=a+b,\ N=a-b,\ U=aP,\ V=bN$. One has
$$
 P=-17,\quad N=-257,\quad H=193^2,\quad K=94849,\quad G=3^4\cdot467.
$$
Here $467$ and $94849$ are primes. At each $p\mid n$ all these labels are units. The target can be translated by a rational root image to the Kummer pair $\alpha=(-GK,HK)$. All roots on $Y^2=X(X+nUK)(X+nVG)$ have pairwise difference of valuation one. Hence the local root images have independent valuation pairs and span the two-dimensional Kummer image. Its only pair of unit square classes is trivial. Equivalently the local condition on the fibre at $p$ is
$$ (-GH/p)=(KH/p)=1. $$
These two signs are precisely $(p/467),(p/94849)$: $-467$ is a negative fundamental discriminant, $94849\equiv1\bmod4$, and the other factors are squares. This proves necessity for each individual prime factor of $n$.

For sufficiency, the conditions imply $n$ is square modulo both 467 and 94849. At the simple divisor of $G$ the required unit is $nU$, with $(U/467)=1$. At the simple divisor of $K$ one needs $nV$, with $(V/94849)=1$. At 193, $H$ has even valuation and $-1$ is square, so the [exact $H$-place criterion](../conditional/OneOctic.md) always gives a point. All odd prime divisors of $P,N$ are $1\bmod4$. At the odd unit primes of $a,b$, the usual reduced conics provide a nonsingular lift. At 3 both $-G/H$ and $K/H$ are squares in $\mathbb Q_3$, so $D=0,z=1$ works on the covering for all $n$ prime to 3. The real place is soluble because $U>0,V<0,H>0$: set $z=0,D=1$ in the two covering equations. At remaining good primes use the smooth genus-one Hasse bound.

At 2 put $A_0=nUK,\ B_0=nVG$. In each square class $n\equiv1,5,7\bmod8$, the abscissae $0,5/4$ produce local points whose Kummer images multiply to $(-UV,nUH)$. For $n\equiv3\bmod8$ use the two roots $0,-A_0$. The certificate checks representatives $1,3,5,7$ directly. Square scaling gives the same images throughout each class. [Exact integer verification](verify_optimal_local.py)

## Density upper bound on an arbitrary fixed smooth slope

Let $k=a/b$ be any smooth rational slope. If its generic real fibre for positive $n$ can be soluble, then $H>0$. Indeed when $V\le0$ the equation $Hv^2=Kz^2-4nVD^2$ excludes $H<0$, and when $V>0$ one has $k>1$, $U>0$, so $Vu^2+Uv^2=Hz^2$ excludes $H<0$. The nonzero forms $K,G$ are positive. Thus $-GH$ and $-GK$ are negative nonsquares.

Also $KH$ is a nonsquare for every smooth slope with $H>0$. Otherwise
$$ KH=(a-b)^4-4b^4 $$
would give $w^2=t^4-4$ with $t=(a-b)/b$ and $tw\ne0$. Then $(t^2,tw)$ would be a nontrivial point of $y^2=x^3-4x$ with nonzero ordinate, contradicting Fermat's noncongruence of 2. See [Knapp, Corollary 4.4](https://djvu.online/file/cb4aXDsPvyYLd) and [the congruent-number correspondence](https://wstein.org/edu/Fall2002/124/stein/main-05-2003.pdf#page=183).

It follows that the square classes $-GH$ and $KH$ are independent, since their product is $-GK$ modulo squares. At a varying prime coefficient $p$ outside the finite bad support of this fixed slope, the necessary local test at $p$ is that both be squares, as above. The simultaneous-splitting primes in the resulting biquadratic extension have density $1/4$. Additional fixed local conditions can only restrict this set. The slope in (1) attains the bound. This comparison is across **one fixed slope at a time**. Distinct slopes can contribute different prime sets.

## The sharp order for all squarefree coefficients at a fixed slope

For any fixed smooth rational slope, the number of positive admissible squarefree $n\le X$ whose fibre is everywhere locally soluble is $O_k(X/(\log X)^{3/4})$. Indeed, off its fixed finite support each prime factor of $n$ must split completely in the foregoing biquadratic field. The squarefree multiplicative indicator of integers supported on this prime set has prime mean $1/4$. Its one-variable mean is $\asymp X(\log X)^{-3/4}$ by [Loughran–Matthiesen, Theorem 1.9](https://ems.press/content/serial-article-files/48228#page=5) or the ordinary Selberg–Delange theorem for congruence classes of primes. Choices at the finitely many support primes cost a fixed factor. A finite union of fixed slopes has the same upper order.

At $-137/120$ the upper order is attained, already after excluding all of $S$. Indeed (1) identifies *every* squarefree integer supported on the indicated prime set. The additional restriction that all prime factors are $1\bmod3$ reduces the prime mean to $1/8$ by the independence of the modulus 3 from the two conductors $467,94849$. The resulting subset has order $X(\log X)^{-7/8}$. Thus a proportion tending to one within the displayed family has a prime $2\bmod3$ to exponent one and lies outside the initial Eisenstein norm family. In particular the count of such locally soluble coefficients outside that old family still attains the order $X(\log X)^{-3/4}$.
