# Moving between the two quotient pencils

Fix a positive square-free nonsquare $n$ coprime to $290$ and write the coordinate-sign quotient as
$$
                  S_n:\quad x^4+y^4+Z^2=2n^2D^4 .
$$
The two conic pencils and the local conditions on the square-free multiplier in $Z$ are established in [the quotient proof](FixedCoefficientQuotient.md). Here we compute how switching between pencils affects the remaining square condition.

## The two parameters

Let $u=x+y,\ v=x-y,\ T=x^2+y^2+Z$. On the open chart where the fractions are finite take
$$
             k=\frac{T+2nD^2}{Z-v^2},\qquad
             q=\frac{T+2nD^2}{Z-u^2}.
$$
These are the two pencils. For the parameter $l$ obtained by simply replacing $Z$ by $-Z$ in the first expression, the exact change of coordinate is $l=-(q-1)/(q+1)$. For a fixed $k$ put $H=k^2-2k-1,\ K=k^2-2k+3,\ G=3k^2+2k+1,\ U=k(k+1),\ V=k-1$. On its conic the equations are
$$
    H u^2=-GZ+4nUD^2,\qquad H v^2=KZ-4nVD^2 .
$$
Expansion gives $(T-2nD^2)(T+2nD^2)=(Z-v^2)(u^2-Z)$. Consequently
$$
             q+\frac1k=\frac{-4nD^2}{u^2-Z}
                       =\frac{-nH r}{nU r-k^2},\qquad
                             r=D^2/Z.                            \tag{1}
$$
In particular $q$ on a fixed smooth fibre is a nonconstant fractional linear function of the Kummer abscissa $X=-4n^2UVr$.

The other normalization gives another explicit local invariant. With $s=k-1$, $t=l-1$ and $z=Z/(2nD^2)$ one has $t=(s-2z)/(1-zs)$, so
$$
 \frac{H(l)}{H(k)}
    =\frac{1-2z^2}{(1-zs)^2}
    \ \sim\ \frac{x^4+y^4}{2n^2D^4}
           \quad\text{in }\mathbf Q(S_n)^\times/\mathbf Q(S_n)^{\times2}.
$$
In particular the ratio is a Gaussian norm.

## Exact tests at the two rational branch values

Fix a rational $k>3$. Solving (1) and the two quadratic equations at the values $q=1,-1$ gives
$$
\begin{array}{c|ccc}
 q & Z/D^2 &u^2/D^2&v^2/D^2\\\hline
 1 & 2nk/(k+1)&-2nk/(k+1)&2n(k-2)/(k+1)\\
-1 & 2n/(k-1)&2n(2k+1)/(k-1)&-2n/(k-1).
\end{array}
$$
The residue fields are obtained by taking square roots of the last two entries; the four points are distinct. In each row exactly one of those entries is negative. The field contains $i$ precisely when a negative entry or its product with the positive entry is a rational negative square. This gives the exact alternatives
$$
\begin{array}{c|ll}
 q=1  & 2nk/(k+1)\text{ is a square}, &\text{or } k(k-2)\text{ is a square},\\
 q=-1 & 2n/(k-1)\text{ is a square},  &\text{or } 2k+1\text{ is a square}.
\end{array}                                                     \tag{2}
$$

Suppose $n$ has a prime $p\equiv2\pmod3$ to the first power. Here $p\ge5$ by admissibility. The $n$-dependent test in the first row forces $k$ to reduce to $0$ or $-1$ modulo $p$, since $k/(k+1)$ has odd valuation. That in the second row forces reduction to $1$ or $\infty$, since $v_p(k-1)$ would be odd. At each of these four primitive projective directions the quotient conic $Ku^2+Gv^2=4nHD^2$ is already locally insoluble. Indeed $K,G,H$ are units in primitive homogeneous coordinates and the reduced left-hand binary form is a scalar multiple of $u^2+3v^2$ or $3u^2+v^2$. It is anisotropic modulo $p$. Its valuation on a nonzero pair is even, whereas the valuation of $4nHD^2$ is odd. Thus at a rational conic point both alternatives involving $n$ in (2) have been excluded.

The two remaining alternatives cannot hold simultaneously either. Set $2k+1=t^2$; the other condition gives $(t^2-1)(t^2-5)=(2s)^2$. This yields $(X,Y)=(t^2,2st)$ on
$$
                     E_0:\quad Y^2=X(X-1)(X-5).
$$
We record the elementary two-descent calculation for this small curve. Use the Kummer pair $(X,X-1)$ with the derivative convention. Only the primes $2,5$ and infinity are needed. Local-image generators are witnessed by $X=0$ over the reals, $X=0,1,-12$ at $2$, and $X=0,-38$ at $5$. For an odd prime $p$ encode a class as twice its valuation bit plus its unit nonsquare bit. At $2$ use four times the valuation bit plus the unit codes $1\mapsto0,7\mapsto1,5\mapsto2,3\mapsto3$. The displayed generators then give $(0,1)$ at infinity, $(2,1),(0,1),(2,3)$ at $2$, and $(2,0),(1,0)$ at $5$. The local dimensions are $1,3,2$ since the two-torsion is rational. Among the $8^2$ signed pairs supported on $2$ and $5$ only $(1,1),(1,-1),(5,1),(5,-1)$ pass, all coming from $E_0[2]$. Thus $E_0$ has rank zero. The good reductions have orders $4$ at $3$ and $8$ at $11$, so there is no rational torsion beyond $E_0[2]$. The possible finite $X$ are $0,1,5$, none giving a rational $t$ with $t^2=2k+1>7$. Hence no admissible coefficient outside the Eisenstein norm family has a soluble fixed quotient fibre with both rational branch fields in (2) containing $i$.

One also cannot add either of the $n$-independent tests in (2) to the strongest easy $H$ condition $H\in\mathbf Q^{\times2}\cup2\mathbf Q^{\times2}$. If $k(k-2)=s^2$, then $s^2+1=(k-1)^2$ and $s^2-1=H$. A square $H$ gives a non-torsion candidate with nonzero ordinate on $Y^2=X^3-X$ by $X=s^2$, and a twice-square $H$ does the same on $Y^2=X^3-4X$ by $X=2s^2$. Both curves have only two-torsion as rational points. If $2k+1=t^2$, then $4H=t^4-6t^2+1$. The quartic $w^2=t^4-6t^2+1$ has Jacobian isomorphic to $Y^2=X^3-X$ by the binary quartic invariants, and its two points at infinity and the two over zero exhaust its rational points. The twice-square alternative would make $2(a^4-6a^2b^2+b^4)$ a square for relatively prime numerator and denominator $a,b$ of $t$. If they differ in parity its $2$-adic valuation is one; if both are odd it is three. Both are impossible.

## Translation and the two rational base parameters

Let $P$ be a nontrivial quadratic lift of a point on the fixed conic: it lies on the original genus-one curve $C_k$ over $L=\mathbf Q(\sqrt h)$, and $\sigma P=\iota P$ for the involution $\iota$ changing the sign of the lifted third coordinate. Let $\Phi:C_k\to E_k$ be the standard $2$-covering. For a rational Jacobian point $R\in E_k(\mathbf Q)$, $\sigma(P+R)=\iota(P-R)$ since $\iota$ acts by inversion on the Jacobian and $\sigma R=R$. The second pencil is invariant under $\iota$. By (1), equality of two values of $q$ on this smooth curve is equivalent to equality of the corresponding $X$ coordinates on the Jacobian, as projective-line values. Hence
$$
 q(P+R)\in\mathbf P^1(\mathbf Q)
       \quad\Longleftrightarrow\quad
 \Phi(P)+2R=\pm\bigl(\Phi(P)-2R\bigr)
       \quad\Longleftrightarrow\quad 4R=0\ \text{or}\ 2\Phi(P)=0 .
$$
The test describes exactly when a rational translation in one pencil keeps a rational parameter in the other for this quadratic lift.

The remaining constructive descent condition is $\Phi(P)\in(1-\sigma)E_k(L)$, as proved in [the quotient note](FixedCoefficientQuotient.md). The calculations above restrict operations on the two fibres but do not demonstrate this condition for arbitrary $n$.
