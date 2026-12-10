# A positive-rank Jacobian for every nonsquare coefficient

Fix a positive rational nonsquare $n$. Infinitely many smooth rational Nakao fibres have a Jacobian with a specified rational point of infinite order. For this family the original covering differs from that point's Kummer image by a single square class in a rational two-isogeny descent. The construction is elementary and works without an existing point of $X_n$. The point on the Jacobian alone does not solve the covering.

## A rational section after a change of parameter

Choose a rational $s>0$ with $n/4<s^2<n$. Put $a=3n$, $b=n-4s^2$, $k=a/b$, $d=(n-s^2)/3$ and
$$
 U=a(a+b),\quad V=b(a-b),\quad H=a^2-2ab-b^2,\quad K=H+4b^2,\quad G=4a^2-H.
$$
Use $A=nUK$ and $B=nVG$ as the shifts on the Jacobian $E:y^2=x(x+A)(x+B)$. Then
$$
  P=(X,Y)=(-36n^3V,\ 36n^3sVH)
$$
is a rational point. Indeed $X+A=36n^2s^2H$ and $X+B=-nVH$. Multiplying the three factors proves the curve equation. The first two Kummer coordinates of $P$ are $(-nV,H)$. The original class is $m=(-UV,nUH)$, and $U=36nd$ shows that their quotient is $(d,d)$. The underlying plane identity over $\mathbf Q(\sqrt d)$ gives the quartic point $(s+\sqrt d,\sqrt d-s,2\sqrt d,1)$. All formulas for the rational Jacobian point can be checked directly without adjoining a square root. [Lean identities](EisensteinSection.lean) · [Kummer model](../selmer/selmer1019.md)

## Forcing infinite order

Here $k<-1$, $A>0$, $B<0$ and $A-B=nH^2$. The rational two-torsion images at $0,-A,-B$ are respectively $(AB,A),(-A,A(A-B)),(-B,A-B)$. The first two have a negative first coordinate. The last has nonsquare second coordinate $nH^2$. Consequently no nonzero rational two-torsion point is divisible by two. Every torsion point has the same image modulo two as a rational two-torsion point, since odd torsion is divisible by two. The first Kummer coordinate of $P$ is positive. Thus $P$ has infinite order as soon as both $-nV$ and $H/n$ are nonsquares. The first condition rules out the identity class and the second rules out the remaining root at $-B$.

Choose a prime $p$ for which $v_p(n)$ is odd. For $v_p(s)$ sufficiently negative the leading term $-16s^4$ dominates in both $V=2(n-4s^2)(n+2s^2)$ and $H=2n^2+32ns^2-16s^4$. The two valuations $v_p(V)$ and $v_p(H)$ are even, including when $p=2$. Thus the same prime makes both $v_p(-nV)$ and $v_p(H/n)$ odd. Weak approximation meets this one condition and the real interval on $s$. The nonconstant rational function $k(s)$ gives infinitely many distinct slopes. For example $n=1193,\ s=30$ gives $k=-3579/2407$, and $n=1019,\ s=20$ gives $k=-3057/581$; in each case the two nonsquare tests pass by taking integer square roots of reduced numerators and denominators.

## The remaining scalar descent

For $d$ nonsquare the original fibre has a rational point exactly when the isogeny quartic
$$
             w^2=d r^4-2(A-2B)r^2t^2+(A^2/d)t^4
$$
has a rational point with $(r,t)\ne(0,0)$. Indeed translate the selected root $-B$ to zero. The two-isogenous curve is
$$
 E':\quad y'^2=x'(x'^2-2(A-2B)x'+A^2).
$$
The rational points on $E$ having square third Kummer coordinate form the image of the dual isogeny. For a finite nonzero $x'$ the image's first two shifted coordinates are $(x'-A)^2/(4x')$ and $(x'+A)^2/(4x')$, so their classes are both that of $x'$. The case under consideration has positive $d$, nonzero discriminant and nonsquare $n$. At the other two roots the third coordinate is negative; at the root $-B$ the usual derivative convention applies. Finally $x'=d(r/t)^2$ gives the displayed quartic. If $d$ is nonsquare, neither $r$ nor $t$ can vanish at a rational point of that quartic. Adding the original rational point $P$ in the Kummer group recovers the target class $m$. [Two-isogeny descent formulas](https://www.dpmms.cam.ac.uk/~taf1000/papers/higherdesc.pdf#page=12)

A definite local restriction limits this parameterization. Suppose $n$ is squarefree and a prime $p\mid n$ satisfies $p\equiv5\bmod12$, $p>3$. If $v_p(s)\le0$ then $k\equiv0\bmod p$. With $b$ normalized to $1$, the two covering equations reduce to $u^2=z^2$ and $v^2=-3z^2$ there. Since $-3$ is a nonsquare, $u,v,z$ vanish modulo $p$. If $v_p(s)>0$, then $k\equiv3\bmod p$ and $v^2=3z^2$ gives the same conclusion since $3$ is a nonsquare. In either case $V$ is a unit and $D$ must be a unit at a primitive local point, contradicting valuation one in $4nVD^2=Kz^2-Hv^2$. Thus this family cannot supply the first point for those coefficients, even though their Jacobians can have positive rank. The explicit solution on $X_{1193}$ from another slope is consistent with this calculation.

## Genuinely quadratic points over many real quadratic fields

For a nonsquare $d>0$ occurring above let $L=\mathbf Q(\sqrt d)$. In the coordinates $(u,v,z,D)=(x+y,x-y,z,D)$ twist the surface by the sign change $(u,v,z,D)\mapsto(-u,v,-z,D)$. The twist over $\mathbf Q$ has equation
$$
         d^2u_0^4+6d u_0^2v^2+v^4+8d^2z_0^4=16 n^2D^4 .
$$
It is identified with $X_n$ over $L$ by $u=\sqrt d\,u_0,\ z=\sqrt d\,z_0$. The plane point above gives the rational point $(u_0,v,z_0,D)=(2,2s,2,1)$ on the twist. Both pencils with parameters
$$
         k=(T+2nD^2)/(z^2-v^2),\qquad l=(T+2nD^2)/(z^2-u^2)
$$
descend, where $T=(u^2+v^2)/2+z^2$. On every smooth fibre of either pencil this involution is translation by a point of order two. Indeed it has no fixed point there: setting either signed pair of coordinates equal to zero leaves two independent columns of the two diagonal equations. A fixed-point-free involution on a genus-one curve is a translation. It acts trivially on its Jacobian, and the multiplication-by-two covering map is invariant under this translation. Thus both the Jacobian and the covering map on the twisted fibres are defined over $\mathbf Q$.

The fibre above the particular $k(s)$ contains a rational point of the twisted surface and has the positive-rank Jacobian just proved. It follows that the twisted surface has Zariski-dense rational points. For clarity, the proof from [DensityFromPoint.md](../geometry/DensityFromPoint.md) applies here with the same identity $kl=-(T+2nD^2)/(T-2nD^2)$. On that first smooth fibre the second parameter ramifies at its geometric $D=0$ points, above the smooth value $l=-1/k$. The inverse image of bounded-order torsion under the second pencil's multiplication-by-two covering is finite étale over its smooth base. The ramified first fibre cannot be one of those multisections. Its infinitely many rational points therefore hit infinitely many second fibres at nontorsion points. This proves density.

Transporting these points to $X_n$ gives a Zariski-dense set over $L$ with the stated Galois sign action. Outside the fixed locus of the sign involution they have degree exactly two. The field $L$ can be made to range over infinitely many distinct real quadratic fields: at each stage choose a new odd prime outside all earlier discriminants and $6n$ with a simple root of $n-s^2$ modulo that prime. The elementary prime-divisor theorem of Schur supplies infinitely many choices. Impose valuation exactly one there in addition to the rank and real conditions. Then $d=(n-s^2)/3$ defines a new ramified quadratic field. These quadratic points do not establish a first rational point over $\mathbf Q$.

## The local character on a restricted subfamily

There is one automatic gain on the entire displayed rank-section family. At every ordinary prime $p\nmid 6n$ dividing $K$ with $s$ integral and a primitive slope, $nV$ is a square unit. In the unscaled coordinates the identity
$$
        6(2s^2 V+n b^2)=bK,\qquad K=6(n^2+8s^4)
$$
makes $nV\equiv-(nb)^2/(2s^2)\bmod p$. At a root of $K$ one has $((a-b)/b)^2=-2$, so the last residue is a square. Here $s,b$ are units at that root. If $v_p(s)<0$, the primitive slope instead reduces to $a=0$, where $K$ is a unit. Common scaling of $a,b$ multiplies $V$ by a square.

One can also hold the remaining character fixed. Take $s=2nxy/(y^2+nx^2)$ for coprime integers $x,y$. Write $W=y^2+nx^2$ and $T=y^2-nx^2$. Clear the slope to
$$
 a=3W^2,\quad b=W^2-16n x^2y^2,\quad P=a+b=4T^2,\quad M=a-b .
$$
Away from $6n$ these coordinates are primitive: a common prime would divide $W$ and $xy$, which is impossible. Now $nU=12n(WT)^2$ and $4a-3P=48nx^2y^2$. At a prime of $M$ or $H$, the class $-3n$ is a square. For $M$ use $4a-3P=-P$ at its root. For $H$ use $(2a-P)^2+P(4a-3P)=2H$. Thus a prime with $(3n/p)=+1$ passes at both groups. At $G$ this character already gives the required $nU$ test. At $P$ the valuation is even and $n$ is a square unit since $y^2=nx^2$ modulo $p$. This suffices also when $-1$ is a nonsquare: at the collision take $D=1$, scale $u,z$ by $p^{v_p(P)/2}$, solve their unramified norm equation on units, and recover the other square root near $4n$. The ordinary tests at $a,b$ are automatic. Consequently all possible failures outside $6n$ are among the prime divisors of $M H G$ at which the single rational character of $3n$ is negative.

If the slope-$3$ fibre of this $n$ is everywhere locally soluble, the new slopes can meet every prescribed finite collection of local conditions of solubility: take $x/y$ sufficiently close to zero there, where the slope is $3$. Infinitely many also have the nontorsion point above. The degree-two map from $x/y$ to $s$ ramifies only above $s^2=n$; neither the roots of $V(s)$ nor those of $H(s)$ used to prevent torsion satisfy $s^2=n$. Their simple roots therefore remain simple after this substitution. Impose an odd valuation at two fresh primes using the prime-divisor argument above and weak approximation, and keep the real condition $n/4<s^2<n$. This provides simultaneous control on these fibres for the stated class of coefficients. It gives no unrestricted zero-failure assertion.
