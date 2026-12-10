# A prime class admitting every finite product on one original fibre

Let $\mathcal P$ be the set of primes $p$ with
$$
 p\equiv1\bmod8,\qquad
 (p/3)=(p/7)=-1,\qquad
 (p/q)=1\quad(q=5,13,53,113,233,5851).
$$
Its prime density is $1/1024$ by CRT. It contains $q_0=1049$. Every member is $17\bmod24$, so any nonempty squarefree product of its members is outside the norm family $3u^2+v^2$.

**Theorem.** Let $n=p_1\cdots p_r$ for **any** number of distinct primes in $\mathcal P$, including the empty product $n=1$. On the fixed rational slope $39/14$, the Nakao fibre of the original quartic is everywhere locally soluble. Define the symmetric binary matrix $L$ by $L_{ij}=[p_j]_{p_i}$ off the diagonal and $L_{ii}=\sum_{j\ne i}L_{ij}$. Then its Jacobian has
$$
 \dim_{\mathbb F_2}\operatorname{Sel}_2(E_n)=3+\dim_{\mathbb F_2}\ker (I+L)^2 .
$$
In particular **$X_n(\mathbb Q)\ne\varnothing$ whenever $\det(I+L)=1$**, including every one- or two-prime product in this whole class. This deduction uses the low-Selmer-corank result cited in [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6). The determinant criterion covers more than $41.9\%$ of the uniform mutual-symbol patterns for each fixed number of factors. On a refined positive-density class, every three-prime product also gives an original point, as proved below.

There is also a single infinite sequence of distinct primes in $\mathcal P$ for which **every finite subproduct has an original rational point on the same slope** $39/14$. Recursively choose each new prime to be a nonzero quadratic residue modulo every preceding prime, using CRT and Dirichlet at each finite step. Reciprocity then gives $L=0$ on every finite subsequence. One uses the prime factors of the prescribed product itself as the coefficient, with no fixed prefactor.

## Local images and dimension

At $a=39,b=14$ the constants are
$$
 U=39\cdot53,\quad V=14\cdot25,\quad
 H=233,\quad K=3^2\cdot113,\quad G=5851.
$$
Take $A_0=UK,\ B_0=VG,\ A_0-B_0=H^2$. The Kummer coordinates are the classes of $X$ and $X+nA_0$ on $Y^2=X(X+nA_0)(X+nB_0)$; the target is $(-UV,nUH)$. The full local-image calculation on the fixed support gives the following certificates.

| Slope | Coefficient | Global square-class bits | Rank of the local equations | Selmer dimension |
|---|---:|---:|---:|---:|
| $39/14$ | $1$ | 20 | 17 | 3 |
| $39/14$ | $1049$ | 22 | 19 | 3 |
| $-63/22$ | $1049$ | 24 | 21 | 3 |

Each entry includes membership of the actual target. The independent [integer verifier](verify_coreless_products.py) checks that the displayed supports exhaust the bad primes, verifies witnesses for a basis of each local image, and calculates the ranks from the complete local conditions.

At every varying prime the bits of $(A_0,B_0,H^2)$ are $(1,1,0)$. The two root images span the local Kummer image by their independent valuations. For a candidate pair with fixed signed parts $\alpha,\beta$ and new exponent vectors $x,y$, the equations are
$$
 (I+L)x=[\alpha]_{q_0}\mathbf1,\qquad
 (I+L)y+x=[\beta]_{q_0}\mathbf1.
$$
They are the equations proved in [the all-length calculation](OneSlopeAllLengths.md) with the fixed coefficient $R=1$. Their constant solution has exponents $[\alpha]_{q_0}$ and $[\alpha]_{q_0}+[\beta]_{q_0}$. The remaining solutions are $((I+L)v,v)$ for $v\in\ker(I+L)^2$. Both residual vectors have even coordinate sum because $(I+L)\mathbf1=\mathbf1$ and $L$ is symmetric. They are locally square at every fixed place by the common unit profile of the varying primes. For even $r$ the constant part has precisely the fixed-place constraints of the $n=1$ certificate; for odd $r$ it has those of $n=q_0$. The target new exponents $(0,\mathbf1)$ satisfy the displayed equations, as follows also from the one-prime certificate. This proves both assertions for all $r$. The uniform sign-space fraction, including its lower bound, is computed in the final section of the linked calculation. It counts possible Legendre patterns and also gives their successive Dirichlet-density proportion for fixed $r$.

## Every triple in one refined class

Additionally impose $(p/s)=(1049/s)$ for each of $s=11,17,41,2731,6257,9619$. The resulting class has prime density $2^{-16}$. At slope $-63/22$ the constants are $H=6257,\ K=3\cdot2731,\ G=9619$, and the fixed-prime support is precisely $2,3,5,7,11,17,41,2731,6257,9619$. The bits of $(A_0,B_0,H^2)$ at 1049 are $(1,0,0)$. The two new-coordinate local matrix is therefore
$$
 M=\begin{pmatrix}1&1\\1&1\end{pmatrix},
 \qquad M^2=0.
$$

For $r=3$ the constant line and the even-weight subspace $V$ are invariant complements for $L$. The trace of $L|_V$ is zero by symmetry and the row sums. If $I+L$ is singular, its restriction to $V$ is singular. The two-dimensional characteristic polynomial of $L|_V$ must then be $(T+1)^2$; in particular $L|_V$ is invertible. Thus $(L|_V)\otimes I_2 + I_V\otimes M$ is invertible, by nilpotence of $M$ or the disjoint spectra. The [odd-block identity](replacement.md) gives the same dimension three and target membership as at the one-prime seed $1049$ at this second slope. If $I+L$ is invertible the first slope already supplies a rational point. Hence every product of one, two or three different primes in the refined class gives a point on the corresponding original quartic.
