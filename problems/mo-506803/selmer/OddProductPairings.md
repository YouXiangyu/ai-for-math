# Odd products and a reversal of rational solubility on the same slope

Take an odd number $r\ge1$ of distinct coefficient primes $p_i$ satisfying the **old local profile** of [the three-symbol criterion](ExplicitPrimeClass.md). The primes may have any of the eight possible triples of governing symbols. Fix $k=-137/120$ and set $n=\prod_i p_i$. For $i\ne j$ let $L_{ij}$ be the nonsquare bit $[p_j]_{p_i}$. Complete the diagonal by $L_{ii}=\sum_{j\ne i}L_{ij}$ in $\mathbb F_2$. Suppose
$$
 \operatorname{rank}_{\mathbb F_2}L=r-1,\qquad
 \prod_i e_{12}(p_i)=\prod_i e_{13}(p_i)=\prod_i e_{23}(p_i)=-1.       \tag{1}
$$
Then the fibre $C_{n,k}$ has a rational point, hence $x^4+y^4+z^4=2n^2D^4$ has an integer solution with $D\ne0$. Such tuples exist for every odd $r$. Each prime is $2\bmod3$.

For example take $14867,\ 66587,\ 1122467$. Each of their three individual fibres at $k$ is everywhere locally soluble and Cassels–Tate obstructed. Their product $1111185004487843$ has a rational point on this same fibre. This rules out extrapolating fixed-fibre failure at the component primes to failure at their squarefree product.

## Local descent for all lengths

Write $A=UK,B=VG$ as above. At every $p_i$ the bits of $A,B,-1$ are all one, and $A-B=H^2$ is square. Write a general pair as
$$
 (\alpha\prod_i p_i^{x_i},\ \beta\prod_i p_i^{y_i})
$$
where $\alpha,\beta$ use only signed old generators. The symbols of the old generators at the various $p_i$ agree by reciprocity, so write their bits as $[\alpha],[\beta]$. At each $p_i$ the local Kummer group is the span of the images of $0,-nA$, with valuation pairs $(0,1),(1,0)$. Namely the images are $(AB,nA)$ and $(-nA,A(A-B))$. Put $h_i=\sum_{j\ne i}L_{ij}$. The first and second unit bits of the first root are $(0,h_i+1)$, and those of the second root are $(h_i,1)$. Matching the two remaining unit coordinates gives
$$
 Lx=[\alpha]\mathbf1,\qquad (L+I)y+x=[\beta]\mathbf1.                  \tag{2}
$$

Since all $p_i\equiv3\bmod4$, quadratic reciprocity yields $L+L^\top=\mathbf1\mathbf1^\top+I$. The row sums vanish. As $r$ is odd the column sums also vanish. Put $E=\mathbf1^\perp$, giving $\mathbb F_2^r=\mathbb F_2\mathbf1\oplus E$. The matrix $L$ preserves this decomposition and vanishes on $\mathbf1$. Under the rank hypothesis its restriction to $E$ is invertible. On $E$, $L+I=L^\top$ is also invertible. Projecting (2) to $E$ proves that both $x$ and $y$ are constant. Both constants can therefore be removed **at all the new primes at once** using the two rational root images. Every resulting old supported pair must be trivial at every $p_i$. Every old local twist class agrees with that of $83$ because $r$ is odd. The pure 2-Selmer space is consequently the same three-dimensional $W=\langle F_1,F_2,F_3\rangle$ as in the one-prime calculation.

Smith's relative formula applies to arbitrary squarefree coefficients with the same old local profile. Every new prime splits all the characters of the indicated fixed classes. Thus the three signs of the full pairing on $W$ are
$$
 B_{12}=-\prod_i e_{12}(p_i),\qquad B_{13}=\prod_i e_{13}(p_i),\qquad
 B_{23}=\prod_i e_{23}(p_i).
$$
By (1) this gives radical exactly $\langle F_1+F_2\rangle=\langle\zeta\rangle$. The low-corank theorem now certifies the rational point as in [the prime case](ExplicitPrimeClass.md).

## Construction for any odd length and the numerical example

For $r=2m+1>1$ choose the cyclic tournament in which the nonzero off-diagonal entries of row $i$ are at $i+1,\dots,i+m$ modulo $r$. Its matrix acts by a cyclic convolution with $f(X)=(m\bmod2)+X+\cdots+X^m$ or its transpose, depending on the chosen cyclic indexing. If $m$ is odd a common $r$th root of unity of $f$ has order dividing $m+1$; if $m$ is even it has order dividing $m$. Both relevant gcds with $r$ equal one. The constant row-sum condition supplies the root $1$ and $X^r-1$ has no repeated roots. Hence the rank is $r-1$. For $r=1$ it is zero. The required directed Legendre signs are consistent by quadratic reciprocity. They can be imposed as the primes are chosen one by one, at the same time as the old profile and the three Artin signs. Indeed the governing fields and the field of the old quadratic characters ramify only over old primes. Each nontrivial product of the new quadratic characters $\chi_{p_i^*}$, $p_i^*=(-1)^{(p_i-1)/2}p_i$, ramifies at one of its newly selected $p_i$. Its field therefore lies outside the former compositum, and these new quadratic characters are relatively independent. Chebotarev realizes every combined choice. Taking all three local governing signs negative for every selected prime is one way to achieve (1).

In the indicated triple the three individual sign vectors $(e_{12},e_{13},e_{23})$ are $(+,-,+)$, $(+,+,+)$, $(-,+,-)$. The actual pairing signs at a prime are $(-e_{12},e_{13},e_{23})$. Thus each prime individually pairs the target nontrivially. The three sign products are all negative and the directed Legendre graph is a three-cycle. [The numerical certificate](verify_odd_products.py) also recomputes the complete 2-Selmer group directly at each prime and at their product. For the product this is an independent calculation with 26 global bits and thirteen local images, giving full dimension five.
