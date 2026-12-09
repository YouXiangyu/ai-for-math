# A pointwise descent certificate for the fibre $n=1019$, $k=-41/12$

The result here uses a published online preprint as a mathematical input. It is an existence proof for one coefficient, without an explicit integral point. It does not establish that every admissible coefficient admits a fibre of the same kind.

## Which covering is being tested?

For coprime integers $a,b$ with $b>0$ and $a\ne0,\pm b$, put
$$
 k=a/b,\quad U=a(a+b),\quad V=b(a-b),\quad
 H=a^2-2ab-b^2,\quad K=a^2-2ab+3b^2,\quad G=3a^2+2ab+b^2 .
$$
The identity $UK-VG=H^2$ implies that $A=nUK$ and $B=nVG$ are distinct nonzero integers for every positive $n$. Consider
$$
 E:\quad y^2=X(X+A)(X+B).
$$
Use the Kummer coordinates $(X,X+A,X+B)$ in the group of triples of square classes with square product. At a root replace the zero entry by the derivative of the cubic there. At infinity use the identity triple. Let
$$
                 m=(-UV,nUH,-nVH).
$$
The product is $(nUVH)^2$. This tuple is in the global Kummer image exactly when the smooth projective intersection
$$
 X=(-UV)r_0^2,\qquad X+Az^2=nUH r_1^2,\qquad
 X+Bz^2=-nVH r_2^2
$$
has a rational point, where $X$ is eliminated and the projective coordinates are $[r_0:r_1:r_2:z]$. Indeed for $z\ne0$ the cubic evaluated at $X/z^2$ is a square by multiplication. At a root the missing class is fixed by the product relation. For $z=0$ all three classes are equal and hence trivial, which is exactly the case accounted for by the point at infinity. The same argument works over each completion.

Set $r_0=2nD,\ r_1=v,\ r_2=u$. Subtraction gives
$$
 H u^2=-Gz^2+4nUD^2,\qquad H v^2=Kz^2-4nVD^2.                 \tag{1}
$$
Consequently
$$
 (k-1)u^2+k(k+1)v^2=(k^2-2k-1)z^2,\qquad
 4nD^2=2(k-1)z^2-u^2-(2k+1)v^2.
$$
For $x=(u+v)/2,\ y=(u-v)/2,\ T=x^2+y^2+z^2$ these identities give
$$
 T+2nD^2=k(z^2-v^2),\qquad k(T-2nD^2)=u^2-z^2 .
$$
Multiplying and using $T^2-2(x^4+y^4+z^4)=(z^2-v^2)(u^2-z^2)$ yields $x^4+y^4+z^4=2n^2D^4$. At a rational projective point $D=0$ would force all coordinates zero by positivity over $\mathbf R$. Clearing denominators therefore gives an integral solution.

## Independent finite calculation

Take $n=1019,\ a=-41,\ b=12$. Then
$$
 A=3752297327,\quad B=-2723897052,\quad
 m_{0,1}=(756204,3054420911)\sim(189051,3054420911).
$$
The finite primes dividing $2AB(A-B)$ are
$$
 S=\{2,3,19,29,41,53,163,467,1019,2521\}.
$$
At every other prime $p$ the three roots are distinct modulo $p$. The local image is exactly the pairs of unit classes. In fact if $X$ has negative valuation, all three valuations are equal and their sum is even. If $X$ is integral at most one factor is a nonunit, and its valuation must be even. At a root the derivative is a unit. Thus only unit classes occur, and they form a group of order four, the size of the local image.

For completeness, the local Kummer image has order $4$ for an odd prime, $8$ for $p=2$ and $2$ over $\mathbf R$. At a finite prime this follows by taking an open finite-index subgroup $M$ of $E(\mathbf Q_p)$ isomorphic to $\mathbf Z_p$ via the formal logarithm. Multiplication by two on the finite quotient has equal kernel and cokernel sizes. The kernel-cokernel sequence gives
$$
 |E(\mathbf Q_p)/2E(\mathbf Q_p)|=|E(\mathbf Q_p)[2]|\,|M/2M|.
$$
All three roots are rational, so the real locus has two components with divisible identity component.

The [independent script](verify1019.py) uses the following local $X$ coordinates as witnesses. These numbers are inputs for the local checks, independent of the global linear algebra used to find them.

| Place | $X$ coordinates |
|---|---|
| $\infty$ | $0$ |
| $2$ | $0,-A,5/4$ |
| $3$ | $0,2$ |
| $19$ | $0,-A$ |
| $29$ | $0,3$ |
| $41,53,1019$ | $0,-A$ |
| $163,467$ | $0,2$ |
| $2521$ | $-A,-A+2521$ |

It checks the product condition for each witness, forms the exact local subgroup by adding each generator to all existing elements, and checks its order against the formula above. At $2$ it encodes the odd residue by the generators $-1,5$, separately from valuation parity. It enumerates every one of the $2^{22}$ pairs of signed square-free integers supported on $S$, retaining those in every displayed local subgroup. No matrix-rank routine from the search is used. The surviving pairs are
$$
\begin{array}{rr}
1&1\\
189051&3054420911\\
75663807&1019\\
565812997&2997469\\
-1446299&7807537\\
-501779037&7955880203\\
-3752297327&3682333\\
-273424272249&3752297327 .
\end{array}
$$
Thus $\dim_{\mathbf F_2}\operatorname{Sel}_2(E)=3$, the target pair belongs to the Selmer group, and $\dim_{\mathbf F_2}E(\mathbf Q)[2]=2$. The target is outside the four images of the rational two-torsion points. Run the script with ordinary Python 3 and SymPy, without optimization flags because the checks use assertions.

## The precise external input

[Colliot-Thélène and Skorobogatov, *Hasse principles from BSD for small Selmer corank*, arXiv:2612.02859v1, pp. 5–6, (5), Theorem 1.2 and Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=5) apply to any elliptic curve over $\mathbf Q$. In this case their bound is
$$
 \operatorname{corank}_{\mathbf Z_2}\operatorname{Sel}_{2^\infty}(E)
 \ \le\ \dim_{\mathbf F_2}\operatorname{Sel}_2(E)-\dim_{\mathbf F_2} E(\mathbf Q)[2]=1 .
$$
Their input for $p=2$ is [OpenAI, *The two-primary Birch–Swinnerton-Dyer formula in Selmer corank at most one*, Theorem 1.1, primary TeX source](https://github.com/openai/math/blob/main/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/01-introduction.tex#L54-L71). Its [Selmer convention](https://github.com/openai/math/blob/main/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/01-introduction.tex#L24-L28) includes the real place. The theorem includes full rational $2$-torsion and arbitrary reduction at $2$. The [pointwise rational-two-torsion version, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/build/sections/introduction.tex#L13-L37) also explicitly covers this case.

These preprints give finiteness of the Tate–Shafarevich group under the indicated corank bound. With finiteness, the nondegenerate alternating Cassels–Tate pairing forces the $2$-rank of this group to be even. The usual exact Kummer sequence bounds that rank by one. Hence it is zero, the Mordell–Weil rank is one, and every $2$-Selmer class is represented by a rational point. In particular (1) has a rational point. This is the content of Corollary 1.3(ii) in this instance.

The [release history](https://github.com/openai/math/blob/main/history.md) checked on 9 December 2026, whose latest entry was 4 December, lists no withdrawal of either cited theorem. The two manuscript README files describe citation updates. This is a check of the stated hypotheses and release status, not a fresh verification of the long analytic proofs. The arithmetic enumeration above remains valid independently of this external input.
