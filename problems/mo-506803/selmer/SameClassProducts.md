# Same-coefficient switching for every product of one, two or three primes in a single class

Fix the following set of rational primes **before choosing any of the factors**:
$$
 \mathcal Q=\{p:\ p\equiv131\bmod8,\quad (p/q)=(131/q)\text{ for each }q\in S_o\},
$$
where
$$
 S_o=\{3,5,7,11,13,17,19,97,241,499,881,9337\}.
$$
Primes dividing the modulus are omitted. This set has prime density $2^{-14}$: there are four odd residue classes modulo eight and twelve independent odd-prime signs. For example it contains the entire single reduced progression $131\bmod(8\prod_{q\in S_o}q)$. The prime $131$ is itself allowed. Every member is $2\bmod3$ and avoids $2,5,29$.

**Theorem.** For **any** one, two or three distinct members of $\mathcal Q$, their product $n$ has an integral solution
$$
        A_1^4+B_1^4+C_1^4=2n^2D^4,\qquad D\ne0.
$$
There is no further restriction on the pairwise Legendre symbols of the chosen factors. One may use slope $3$ for one prime and slope $-91/6$ for two. For three primes choose between slopes $3$ and $-7/6$ as described below. The empty product $n=1$ has the elementary solution $(1,1,0,1)$. Every nonempty product here lies outside the Eisenstein-norm class, since any individual prime $2\bmod3$ dividing a value $x^2+3y^2$ must divide both coordinates.

The result uses two-descent on the **very same coefficient** to choose the fibre. The passage from the three-dimensional Selmer group to a rational point uses [Colliot-Thélène–Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), with the low-corank BSD input stated there. It does not prove the assertion for arbitrary admissible coefficients.

## 1. Local block equations

Fix a split cubic $E_N:Y^2=X(X+NA)(X+NB)$, with $N>0$ squarefree and $A,B,A-B$ nonzero integers. Let the fixed support contain infinity, $2$ and all primes of $NAB(A-B)$. Choose an odd prime $q$ outside it. In this section $p_1,\ldots,p_r$ are distinct primes outside that support, each locally in the same unit square class as $q$ at every fixed place. They may include $q$. Write
$$
 \epsilon=[-1]_q,\quad a=[NA]_q,\quad b=[NB]_q,\quad c=[N(A-B)]_q,\quad
 M=\begin{pmatrix}\epsilon+a&a+b\\a+c&a\end{pmatrix},
$$
where brackets denote nonsquare bits. Define $L_{ij}=[p_j]_{p_i}$ for $j\ne i$ and $L_{ii}=\sum_{j\ne i}L_{ij}$. For $t=N\prod p_i$ write a candidate global square-class pair as
$$
          (\alpha\prod_i p_i^{x_i},\ \beta\prod_i p_i^{y_i}),
 \qquad z_i=(x_i,y_i)^{\mathsf T},\quad u=([\alpha]_q,[\beta]_q)^{\mathsf T},
$$
with $\alpha,\beta$ signed units supported at the fixed places. Then at each $p_i$ the equations are
$$
               \sum_j L_{ij}z_j+M z_i=u. \tag{1}
$$
For verification, the root images $(AB,tA),(-tA,A(A-B))$ have valuation bits $(0,1),(1,0)$ there, so they must occur with coefficients $y_i,x_i$. Equating the unit parts in both coordinates and using reciprocity for fixed units gives (1). At the old places the candidate is locally represented by $(\alpha q^{\sum x_i},\beta q^{\sum y_i})$. The curve itself is locally a square twist of $E_{Nq}$ if $r$ is odd, and of $E_N$ if $r$ is even.

For odd $r$ the [replacement lemma](replacement.md) therefore gives
$$
 \operatorname{Sel}_2(E_t)\simeq\operatorname{Sel}_2(E_{Nq})\oplus
 \ker((L|_V)\otimes I_2+I_V\otimes M),\quad V=\{v:\textstyle\sum_i v_i=0\}.
 \tag{2}
$$
The constant block transfers $q$ to the product in both coordinates. The complementary kernel vanishes if and only if the two matrices have disjoint spectra over $\overline{\mathbf F}_2$, by triangularization. If an original Kummer pair uses neither $q$ nor the $p_i$ and is locally square at $q$, it transfers unchanged.

**Even-pair transfer.** For $r=2$, if $\det M=1$, there is instead an exact isomorphism
$$
                 \operatorname{Sel}_2(E_{Np_1p_2})\simeq \operatorname{Sel}_2(E_N), \tag{3}
$$
independent of the mutual symbol. The inverse direction, removing two given prime factors, is included. For $w=z_1+z_2$, adding the two equations (1) gives $(M+\epsilon I_2)w=0$, since $L_{12}+L_{21}=\epsilon$. As $\operatorname{tr}M=\epsilon$, the determinants of $M+\epsilon I_2$ and $M$ agree, hence $w=0$. With $z_1=z_2$ the row sums of $L$ give $Mz_1=u$, which has exactly one solution. At the old places the two added factors cancel in each square class, and the twist multiplier $p_1p_2$ is a local square. Thus each old Selmer pair extends uniquely and conversely. In particular if a distinguished constant pair is square at $q$, the extension adds no exponents. This even-pair transfer requires the stated local match and determinant. Mere solubility of an unspecified fibre on the multiplied surface would not give it.

## 2. Three seed calculations

For the original pencil use $A=UK,\ B=VG,\ A-B=H^2$, and work with the normalized target $\alpha=(-GK,HK)$ obtained by multiplying the covering by the root image at zero. Here $N=1$. The following seed calculations are exact.

| slope | seed coefficient | $A$ | $B$ | target in Selmer | full dimension | $([A]_{131},[B]_{131})$ |
|---|---:|---:|---:|---|---:|---|
| $3$ | $131$ | 72 | 68 | yes | 3 | $(1,1)$ |
| $-7/6$ | $131$ | 1687 | $-7722$ | yes | 3 | $(1,0)$ |
| $-91/6$ | $1$ | 73335535 | $-13844034$ | yes | 3 | $(1,0)$ |

The first two dimensions use the $131$-twisted coefficients, not the base coefficients in the third and fourth columns. At the last slope $H=9337,\ K=9481,\ G=23787$. Both entries of its target are square units at $131$. The [verifier](verify_same_class.py) checks the dimensions by exact rational-square-class arithmetic on the full fixed support and explicit generating $X$ coordinates at every place. It checks the last two target signs at $131$ separately. This table is the finite input to the result for arbitrary products.

At all three slopes $\epsilon=1$ and $c=0$. Thus the first matrix is
$$
 M_0=\begin{pmatrix}0&0\\1&1\end{pmatrix},\qquad
 M_1=\begin{pmatrix}0&1\\1&1\end{pmatrix}
$$
at each of the other two slopes. Their characteristic polynomials are respectively $T(T+1)$ and $T^2+T+1$.

For a single $p\in\mathcal Q$, use (2) with $q=131$ and $r=1$ at the first slope; the complementary space is zero. For any two use (3) at $-91/6$. Both target entries are square at $q$, so the unchanged normalized class is an actual Selmer class there too.

For three primes, the constant line and $V$ are invariant complements for $L$. Its restriction to its constant line is zero. By reciprocity,
$$
           \operatorname{tr}(L|_V)=\sum_{i<j}(L_{ij}+L_{ji})
                                  =\binom32=1\pmod2.
$$
The space $V$ has dimension two. Hence the characteristic polynomial of $L|_V$ is either $T(T+1)$ or $T^2+T+1$. Choose the slope whose $M$ has the other polynomial. In the first case this is $-7/6$, and in the second it is $3$. Formula (2) now proves dimension three for the original given product and membership of its normalized target. Applying the cited corollary and the pencil reconstruction proves the theorem.

## 3. Why the same two-descent argument does not automatically handle five factors

More generally, fix any finite pool of smooth rational slopes and any reduced progression of primes $3\bmod4$. There exist arbitrarily large five-tuples of distinct primes in that progression for which **no slope in the pool gives a dimension-at-most-three certificate** of the original type. This statement concerns that method of certification rather than insolubility.

Choose a prime $q$ in the progression outside all the supports of the pool. Choose the five primes congruent to $q$ at $8$ and every odd fixed prime in the entire pool, and prescribe their mutual symbols to realize the matrix
$$
 L=\begin{pmatrix}
 1&0&1&0&0\\1&1&0&0&0\\0&1&1&0&0\\
 1&1&1&1&0\\1&1&1&1&0
 \end{pmatrix}.
$$
The reciprocal off-diagonal bits are complements and each diagonal is the required row sum. Successive applications of Dirichlet and CRT realize all these requirements, also retaining the original progression and excluding its modulus primes. On $V$ the characteristic polynomial is $T(T+1)(T^2+T+1)$, as follows by a determinant or the companion check. At every slope the trace of $M$ is one, so its characteristic polynomial shares a root with this one. Thus the complementary kernel in (2) is nonzero.

If the normalized target was not locally soluble for the one-prime seed $q$, its constant transfer still fails. If it was, the seed Selmer dimension is already at least three: the rational root images have independent valuation vectors at $q$ and the constant normalized class has negative first entry $-GK$, hence is nontrivial and independent of them. Adding the nonzero kernel puts the new dimension above three. This also explains the usefulness of changing the slope according to the input and of the separate fourth-descent analysis.
