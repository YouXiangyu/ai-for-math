# One rational point forces a positive-rank fibre on the same quartic

Let $n>0$ be a rational nonsquare and let
$$
        X_n:\quad x^4+y^4+z^4=2n^2D^4\quad\subset\mathbf P^3 .
$$

**Theorem.** If $X_n(\mathbf Q)\ne\varnothing$, some smooth rational fibre of one of its signed coordinate pencils has a rational point and a Jacobian of positive Mordell–Weil rank. In particular $X_n(\mathbf Q)$ is infinite. Starting from any rational point, a finite procedure using rational square tests produces a point on such a fibre whose image in its Jacobian has infinite order. The proof gives no a priori bound on the number of steps.

This theorem assumes one initial point at the specified coefficient. It does not prove existence of that first point.

## 1. The negative-slope pencil

We first recall the classical fact
$$
           s^4+t^4=2w^2,\quad s,t,w\in\mathbf Q,\quad (s,t)\ne(0,0)
                   \quad\Longrightarrow\quad |s|=|t| .
$$
If $st=0$ there is no such nonzero solution. Otherwise take $u=s/t,\ v=2w/t^2$. The curve $v^2=2u^4+2$ has a rational point and its Jacobian, by the diagonal binary quartic formula, is $Y^2=X^3-16X$. This elliptic curve is isomorphic over $\mathbf Q$ to $Y^2=X^3-X$, which has rank zero and torsion group of order four; see [curve 32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3). The four affine points $(u,v)=(\pm1,\pm2)$ therefore account for all the rational points. The Jacobian formula can also be found in [Ieronymou–Skorobogatov, proof of Corollary 3.1](https://arxiv.org/pdf/1312.6255#page=6).

It follows that no rational point of $X_n$ has a zero among $x,y,z$: otherwise the classical fact gives $w=nD^2=s^2$ and $n$ would be a square. Also $D\ne0$ by positivity. Put $W=nD^2$, $T=x^2+y^2+z^2$, $u=x+y$, $v=x-y$. Permute the coordinates and change their signs to make $|x-y|>|z|$. For example, take the two largest absolute values with opposite signs. The slope
$$
            k=\frac{T+2W}{z^2-v^2}
$$
then satisfies $k<-1$. Indeed $T+2W-(v^2-z^2)=2(z^2+W+xy)>0$, since $W^2=(x^4+y^4+z^4)/2\ge x^2y^2$.

For this $k$ let
$$
 U=k(k+1),\ V=k-1,\ H=k^2-2k-1,\ K=k^2-2k+3,\ G=3k^2+2k+1 .
$$
The fibre is the intersection
$$
 H u^2=-Gz^2+4nUD^2,\qquad H v^2=Kz^2-4nVD^2 .                  \tag{1}
$$
The identity $UK-VG=H^2$ is immediate. These quadrics have a smooth geometrically connected genus-one intersection at every rational $k\notin\{0,\pm1\}$, since the four diagonal coefficient columns are nonzero and pairwise nonproportional. Rational $k$ cannot be a root of $H,K,G$. Conversely any rational point of (1) gives a point of $X_n$ via $x=(u+v)/2,\ y=(u-v)/2$. These equations follow on expanding
$$
 T^2-2(x^4+y^4+z^4)=(z^2-v^2)(u^2-z^2).
$$
For an explicit two-way Kummer-coordinate calculation see the [pencil descent note](../selmer/selmer1019.md).

Write $\alpha=nUK$ and $\beta=nVG$. The Jacobian is
$$
             E:\quad Y^2=X(X+\alpha)(X+\beta),\qquad
                          \alpha-\beta=nH^2 .
$$
The fibre is the $2$-cover of class $m=(-UV,nUH)$, in the first two square classes $(X,X+\alpha)$. At a root replace the vanishing entry by the derivative of the cubic, and take the identity pair at infinity. The map to the Jacobian at $z\ne0$ has $X=-4n^2UV D^2/z^2$. The covering coordinates have squares proportional to $X,\ X+\alpha,\ X+\beta$ respectively, the corresponding projective coordinates being $2nD,v,u$. In particular the class of the image of any rational point of (1) is $m$ in $E(\mathbf Q)/2E(\mathbf Q)$.

## 2. A torsion test that either succeeds or gives a new point

For $k<-1$, $\alpha>0$, $\beta<0$, and $m$ has positive entries. The Kummer pairs of the three nonzero points of order two, at $X=0,-\alpha,-\beta$ respectively, are
$$
    (\alpha\beta,\alpha),\qquad
    (-\alpha,\alpha(\alpha-\beta)),\qquad
    (-\beta,\alpha-\beta).
$$
None is trivial in square classes: the first entries in the first two pairs are negative, and $\alpha-\beta=nH^2$ is not a square in the third. Hence $E(\mathbf Q)$ has no point of order four. Every rational torsion point has the same Kummer class as some rational two-torsion point, because odd torsion is divisible by two and the $2$-primary torsion now has exponent two.

The first two displayed pairs cannot equal $m$ by sign. The identity class cannot equal $m$ either: if $m$ were trivial, the covering would have a rational point above infinity, with $z=0$. Explicitly the three square classes would all be trivial and the three covering coordinates could be chosen over $\mathbf Q$ with their three weighted squares equal. This would contradict the zero-coordinate exclusion. Thus the only possible torsion class equal to $m$ is
$$
                          (-\beta,\alpha-\beta).                  \tag{2}
$$

If $m$ differs from (2), the Jacobian image of the given point is of infinite order, establishing positive rank. If equality holds, the covering has a rational point above $X=-\beta$, where $u=0$. For an explicit choice take $z=1$ and set
$$
                    D^2=\frac{G}{4nU},\qquad v^2=\frac{H}{U}.
$$
The two square-class equalities $-UV\sim-\beta$ and $nUH\sim\alpha-\beta$ give, respectively, precisely the two required rational squares. Substitution in (1) uses $UK-VG=H^2$. Thus no assumption about the divisibility of the originally given point is needed. After changing signs, this gives a repeated-coordinate point $(s,s,t,D)$ with $s,t>0$ and ratio $t/s=2\sqrt{U/H}$.

## 3. A strict contraction on repeated-coordinate points

Starting with any repeated-coordinate point $(s,s,t,D)$ with $s,t>0$, put
$$
                 r=t/s,\qquad w=nD^2/s^2=\sqrt{1+r^4/2}>0 .
$$
In particular $r\ne1$, since $3/2$ is not a rational square. Use the signed ordering $(x,y,z)=(t,-s,s)$. The prescribed negative slope is now
$$
       k=\frac ab,\qquad a=-(r^2+2+2w),\qquad b=r(r+2).
$$
If the torsion test again gives equality in (2), the next repeated-coordinate ratio is the positive rational number
$$
                r'=2\sqrt{\frac{U_0}{H_0}},\qquad
                U_0=a(a+b),\quad H_0=a^2-2ab-b^2 .
$$
Both $U_0$ and $H_0$ are positive because $k<-1$.

We claim that $|r'-1|<|r-1|$. Reducing by $w^2=1+r^4/2$ gives the two exact identities
$$
\begin{aligned}
4U_0-r^2H_0
 &=-4(r-1)(r+2)\big(r^4-r^3+2r^2w+2r^2+4w+4\big),\\
4U_0-(2-r)^2H_0
 &=-4r(r-1)\big(r^3(r-3)+2w(r^2-2r-2)-4\big).
\end{aligned}
$$
The first parenthesis is positive for $r>0$, since $r^4-r^3+2r^2=r^2(r^2-r+2)>0$. The second is negative for $0<r<2$. Hence when $0<r<2$ the number $r'$ lies strictly between $r$ and $2-r$. When $r\ge2$ the first identity gives $r'<r$, while $r'>0\ge2-r$. This proves the claim in every case.

Were the equality in the torsion test to persist indefinitely, the positive repeated-coordinate ratios would all be distinct. The resulting points $[s:t:D]$ would lie on the fixed smooth plane quartic
$$
                          2s^4+t^4=2n^2D^4.
$$
This curve has genus three. Its rational points are finite by [Faltings' theorem](https://geodesic.mathdoc.fr/item/IM_1983__73_143051/), a contradiction. The procedure therefore terminates at a smooth genus-one fibre with a rational point whose Jacobian image is nontorsion. Identifying that fibre with its Jacobian using a rational origin gives infinitely many rational points on the fibre, and hence on the original surface. $\square$

The input point, the pencil transformations, the repeated points and the tests are all rational computations. Faltings' theorem is used only to prove termination. No assumption on a Tate–Shafarevich group is involved.

The two polynomial identities, positivity of the denominator and the strict contraction over the reals are checked in [Contraction.lean](Contraction.lean).
