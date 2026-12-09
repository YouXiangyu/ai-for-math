# Projecting a full two-descent onto one square class

The calculation below works for arbitrary factorizations. The special progression in [Progression.md](Progression.md) uses it to allow unboundedly many prime factors without controlling their mutual Legendre symbols. Neither the calculation nor that progression proves existence of a successful slope for every coefficient.

## The projected pairing

Take nonzero distinct rational numbers $A,B$ and $E:Y^2=X(X+A)(X+B)$. The two Kummer coordinates are $c=X,d=X+A$ modulo squares, with the usual derivative convention at a root. Write $w=c/d$ and keep $d$ as the second coordinate. In all formulas the Hilbert symbol is written additively, with $0$ denoting a split quaternion.

Let $P$ contain the real place, $2$, and every prime where $A,B$ or $A-B$ is not a unit. Write $F_v=\mathbf Q_v^\times/\mathbf Q_v^{\times2}$ and $T=\bigoplus_{v\in P} F_v$. Equip $T$ with the sum of local Hilbert pairings, written $(\, ,\,)$. Denote by $L$ the diagonal image of the signed square classes supported on $P$. This embedding is injective by the signs and valuation parities. It has $L=L^\perp$ by reciprocity, local nondegeneracy and dimension. Indeed, for $k$ finite places in $P$ the two dimensions are $k+1$ for $L$ and $1+3+2(k-1)=2k+2$ for $T$.

Let $\mathcal K_v\subset F_v\oplus F_v$ denote the local Kummer image in coordinates $(w,d)$. It has dimension $\dim F_v$ by the local group size calculation in [the original descent](../conditional/SelmerDescent.md). It is isotropic for
$$
 ((w,d),(w',d'))\longmapsto (d,w')_v+(d',w)_v .
$$
In fact every element of $\mathcal K_v$ satisfies
$$
 (d,w)_v=(A,w)_v. \tag{1}
$$
For a point outside the roots, expand the Steinberg relation $(-X/A,(X+A)/A)_v=0$ and use $(d,d)_v=(d,-1)_v$. The same identity holds at the identity and at the three roots by the explicit formulas or local continuity. Polarization on the subgroup proves isotropy.

Let $U_v$ be the projection of $\mathcal K_v$ onto $w$. Isotropy and dimension show that the possible second coordinates above $w=1$ are exactly $U_v^\perp$. Put
$$
 U=\bigoplus_{v\in P} U_v,\qquad Z=L\cap U,\qquad D=L\cap U^\perp.
$$
For $x\in Z$ choose any local lifts $(x_v,d_v(x))\in\mathcal K_v$. Define
$$
 \beta(x,y)=\sum_{v\in P}(d_v(x),y_v)_v\qquad (x,y\in Z).
$$
This is well defined because changing a lift adds an element of $U^\perp$. It is bilinear by taking sums of lifts, and alternating by (1) and reciprocity for $A,x$.

**Projection theorem.** There is an exact sequence
$$
 0\longrightarrow D\longrightarrow \operatorname{Sel}_2(E/\mathbf Q)
 \xrightarrow{\,w\,}\operatorname{rad}(\beta)\longrightarrow0.
 \tag{2}
$$
In particular,
$$
 \dim\operatorname{Sel}_2(E)=\dim D+\dim Z-\operatorname{rank}\beta,\qquad
 \dim D=\dim L-\dim U+\dim Z. \tag{3}
$$

Indeed $x\in Z$ has a global second coordinate exactly when $d(x)\in L+U^\perp$. By nondegeneracy this is equivalent to annihilating $L^\perp\cap U=Z$. The kernel at the identity is precisely $D$. At places outside $P$ both coordinates are units modulo squares, which is the entire local condition there. This proves (2), and taking dimensions proves (3).

## Odd places for the quartic pencil

Now take coprime positive integers $a>3b$ and positive squarefree odd $n$, and write
$$
 P_+=a+b,\quad M=a-b,\quad U_0=aP_+,\quad V=bM,\quad
 H=M^2-2b^2,\quad K=M^2+2b^2,\quad G=P_+^2+2a^2.
$$
Use $A=nU_0K,\ B=nVG,\ A-B=nH^2$. Here $U_0$ denotes a scalar and $U$ above denotes the projection space. The three distinguished classes have projected coordinates
$$
 w_0=B,\qquad w_1=-n,\qquad w_2=-nVH. \tag{4}
$$
They come respectively from the roots $0,-A$ and the covering $(c,d)=(-U_0V,nU_0H)$ in the original descent.

For odd $p\nmid n$ the three supports $A,B,H$ are disjoint. Indeed a common prime would divide $H$, where $K=4b^2,\ G=4a^2$ and $abU_0V$ is a unit. Write $\nu$ for valuation parity. The following rules are exact, including at even positive valuations.

* At $p\mid A$, the unit $B$ has square class $-n$. If $B$ is a square or $v_p(A)$ is odd, the conditions are $\nu(c)=\nu(d)=i$ and $wB^i=1$ in square classes. Otherwise the image consists of all pairs of unit square classes.
* At $p\mid B$, the unit $A$ has square class $n$. If $A$ is a square or $v_p(B)$ is odd, the conditions are $\nu(d)=0$ and $dA^{\nu(c)}=1$. Otherwise the image consists of all pairs of unit square classes.
* At $p\mid H$, if $-A$ is a square the sole condition is $c=1$. Otherwise the image consists of all pairs of unit square classes.

For the first rule, if $X$ is a unit or has negative valuation, $X+A$ and $X$ have the same class with even valuation. For $v_p(X)>0$, $X+B$ has class $B$, and the two other valuations have the same parity. If $B$ is nonsquare, the case $0<v_p(X)<v_p(A)$ is impossible, since then $X$ and $X+A$ have the same class. Otherwise the smaller of the two valuations is $v_p(A)$ when $v_p(X)\ge v_p(A)$. This gives the stated inclusions, including the even-valuation case. The second rule follows by interchanging the two translated roots. For the third, shift the colliding pair to $X+A,X+B$ and use the even valuation $v_p(A-B)=2v_p(H)$. The remaining unit in the collision is $-A$. The root cases follow by continuity. Each claimed subspace has dimension two, proving equality.

For $p\nmid6n$ these rules give a short test for the covering in (4). A condition in the right column is required only under the trigger in the middle column. No condition is required at $p\mid a$ or $p\mid b$. All symbols in the last column test units.

| divisor | trigger | required square modulo $p$ |
|---|---|---|
| $P_+$ | $v_p(P_+)$ odd or $-n$ square | $-1$ |
| $M$ | $v_p(M)$ odd or $n$ square | $-1$ |
| $K$ | $v_p(K)$ odd or $-n$ square | $nV$ |
| $G$ | $v_p(G)$ odd or $n$ square | $nU_0$ |
| $H$ | $-nU_0$ square | $-1$ |
| $H$ | $-nU_0$ nonsquare | $v_p(H)$ must be even |

For example at $K$ the target has $i=0$ and $w=-nVH\sim nV$, since $H=-4b^2$ there. At $H$ one has $K=4b^2$ and $U_0/V=(a/b)^2$ in the residue field, giving $c\sim-1$ and $\nu(d)=\nu(H)$. The other entries follow by substituting $a=0,b=0,a=-b,a=b$ or $G=0$ in the local rules. At $3$ the preceding exact rules still apply, even when more than one factor on the same side vanishes.

## A rectangular matrix and an alternating residual form

Assume now that projection onto $w$ is surjective at $2$ and all $p\mid n$, equivalently an isomorphism of the local Kummer image there. The real image also projects isomorphically because $A>B>0$ forces $d>0$ and both signs of $w$ occur. Define three sets of odd primes away from $n$,
$$
\begin{aligned}
 I &=\{p\mid A:-n\text{ is a square at }p\},\\
 J &=\{p\mid B:v_p(B)\text{ odd or }n\text{ is a square at }p\},\\
 N &=\{p\mid H:-A\text{ is a square at }p\}.
\end{aligned}
$$
Use the ordered set $\mathcal B=\{-1,2\}\cup\{p:p\mid n\}\cup J\cup N$ as a square-class basis. Define $R$ by
$$
 R_{p,s}=[s]_p,\qquad p\in I,\quad s\in\mathcal B,
$$
with $[s]_p$ the nonsquare bit. Then
$$
 Z=\ker R,\qquad D\simeq\ker R^{\mathsf T},\qquad
 \dim\operatorname{Sel}_2(E)=|I|+|\mathcal B|-2\operatorname{rank}R-\operatorname{rank}\beta. \tag{5}
$$
Indeed the projected local image is zero at $I$, full at $J,N$, and the unit subgroup at every remaining odd place outside $n$. This proves the first identity. For the second, any element of $D$ is positive, supported on $I$, and must be a square at $2$, the primes of $n$, $J$ and $N$. For $d=\prod_{p\in I}p^{e_p}$ the columns $-1,2$ give exactly $d\equiv1\bmod 8$. Quadratic reciprocity then converts all the remaining columns to the required tests $(d/q)=1$. Conversely these tests give all local kernel conditions. This proves (5).

**Sufficient criterion.** If the covering passes all local tests, $R$ has full row rank, and $|I|=|\mathcal B|-3$, then the Selmer dimension is at most three. If the projected classes (4) are independent it is exactly three. In this case [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), with the low-corank BSD result used there, supplies a rational point on the covering, hence a solution of the quartic. This implication uses that preprint as an external input.

More generally, when (4) are independent and the covering is locally soluble, (5) gives a necessary and sufficient condition for dimension three. The rows of $R$ must be independent, and the induced alternating form on $\ker R/\langle w_0,w_1,w_2\rangle$ must be nonsingular. In particular $|\mathcal B|-|I|-3$ must be nonnegative and even. This conclusion is a restriction on this method of certifying a point. It does not exclude rational points when the dimension is larger.
