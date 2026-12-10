# The six rational genus-one pencils and their generic index

Let $X/\mathbf Q$ be the smooth quartic $A^4+B^4+C^4=2n^2D^4$ with $n$ a positive integer. Denote its hyperplane class by $H$, and set $T=A^2+B^2+C^2$. The quotient by $\tau:D\mapsto-D$ is the degree-two del Pezzo surface $S:A^4+B^4+C^4=2W^2$, via $\pi$ with $W=nD^2$. We use a genus-one fibration to mean a morphism to a smooth projective curve with smooth geometrically connected generic fibre of genus one.

**Proposition.** Up to reparametrizing the base, there are exactly six genus-one fibrations defined over $\mathbf Q$ on $X$. Signed permutations of $A,B,C$ take any one to any other. For each fibration the generic fibre has index four over the rational function field of the base. In particular, a finite extension giving a point on that generic fibre has degree divisible by four. This does not rule out rational points on individual specialized fibres.

## The invariant lattice

For $\epsilon,\eta=\pm1$ let the four curves $C_i$ be given by
$$
 A+\epsilon B+\eta C=0,\qquad T=2nD^2.
$$
Each is a smooth plane conic. Its plane cuts out the union of this conic and the conic with $T=-2nD^2$, by the identity for the sum of three fourth powers when the signed sum of the coordinates is zero. The divisor cut out by $T-2nD^2$ is exactly $\sum_i C_i$: it contains those four distinct conics and has degree eight. Thus $\sum_i C_i=2H$. Adjunction gives $C_i^2=-2$. Signed permutations of the first three coordinates act by the full symmetric group on the four planes. For example the sign changes act transitively, and the permutations stabilizing the all-positive plane permute the other three as the full symmetric group. Hence all distinct pairs have the same intersection number, necessarily two on intersecting $2H$ with a conic.

The Gram matrix is $2J_4-4I_4$ where $J_4$ is the all-ones matrix. It is nonsingular. The four classes therefore span the Galois-invariant rational Picard space, which has dimension four by [Bright, Appendix A.1, A217](https://www.boojum.org.uk/maths/quartic-surfaces/thesis.pdf#page=147), also verified from the $48$ lines in the [earlier calculation](../geometry/verify_picard.py).

Each geometric line meets each conic with intersection number at most one, since the conic's plane contains no line of $X$ and cuts the line in length one. Since the conics sum to $2H$, each line meets exactly two of them. Every pair occurs by the signed-permutation action. Thus for an invariant integral class $L=\sum q_i C_i$ all six numbers $q_i+q_j$ for $i\ne j$ are integers. This implies that all four coefficients are integers or all lie in $1/2+\mathbf Z$. Consequently
$$
 \operatorname{Pic}(\overline X)^{G_{\mathbf Q}}
                   =\mathbf ZH+\sum_i\mathbf Z C_i .
$$

## Descent to a conic fibration

The class of a geometric fibre $F$ is Galois invariant. By the invariant lattice description, $\tau$ fixes $F$. The geometric base has genus zero, since $H^1(X,\mathcal O_X)=0$ and the fibres are connected. Over the algebraic closure the fibration is given by the complete pencil $|F|$, by the projection formula. Hence $\tau$ induces an action on the base.

If this action were nontrivial, the induced map from $\overline S$ to the quotient base would have smooth generic fibre of genus one: a general pair of fibres of the original fibration would be exchanged and identified. Such a fibration on a del Pezzo surface is impossible, since a smooth fibre $L$ has $L^2=0$ and adjunction would give $K_S\cdot L=0$ contrary to ampleness of $-K_S$. Thus $\tau$ acts trivially on the base, and the morphism descends to $S$. In particular the base has a rational point because $S$ does, for example $[1:1:0:1]$. The base is therefore $\mathbf P^1_{\mathbf Q}$.

The general geometric fibre $L$ on $S$ is smooth and connected. From $L^2=0$ and adjunction it has genus zero and $(-K_S)\cdot L=2$. Since $\pi^*(-K_S)=H$, we obtain $F\cdot H=4$.

## Classification and index

Let $d_i=F\cdot C_i$. These are nonnegative integers. Intersecting with $2H=\sum C_i$ gives $\sum d_i=8$. The inverse of the Gram matrix is $J_4/8-I_4/4$. Hence
$$
 0=F^2=\frac{(\sum d_i)^2}{8}-\frac{\sum d_i^2}4,\qquad\sum d_i^2=32 .
$$
A largest entry of at least six makes the sum of squares too large. If the largest entry is five, the remaining entries sum to three and would have to have square sum seven, impossible. Otherwise $\sum d_i^2\le4\sum d_i$ with equality only when each entry is zero or four. The only possibility is thus $(0,0,4,4)$ up to permutation. By the Gram matrix the class is $C_i+C_j$ for the two zero indices.

For existence set $u=A+B$, $v=A-B$, $z=C$ and
$$
 M=T+2nD^2,\quad N=z^2-v^2,\quad P=u^2-z^2,\quad Q=T-2nD^2 .
$$
The quartic identity gives $MQ=NP$. The map $[M:N]=[P:Q]$ is regular because joint vanishing would imply $T=0$ and $u^2=v^2=z^2$, hence all four coordinates zero. For the generic value $k=M/N$ the equations $M=kN,\ P=kQ$ are equivalent to
$$
 (k^2-2k-1)u^2=-(3k^2+2k+1)z^2+4nk(k+1)D^2,\quad
 (k^2-2k-1)v^2=(k^2-2k+3)z^2-4n(k-1)D^2.
$$
These diagonal quadrics have smooth intersection over $\mathbf Q(k)$: the four coefficient columns are nonzero and pairwise nonproportional there, using $k(k+1)(k^2-2k+3)-(k-1)(3k^2+2k+1)=(k^2-2k-1)^2$. A smooth complete intersection of two quadrics in projective three-space is geometrically connected of genus one. This realizes a fibration, and its signed-permutation orbit realizes all six classes. Each class gives a unique complete pencil.

Finally $F\cdot H=4$ and each $F\cdot C_i$ is zero or four. The integral lattice calculation shows that every curve defined over $\mathbf Q$ dominating the base has degree divisible by four over the base. Indeed the degree is the intersection of its class with $F$. Closed points of the generic fibre give such curves by closure, while a hyperplane gives a zero-cycle of degree four on that fibre. This proves the index assertion. $\square$
