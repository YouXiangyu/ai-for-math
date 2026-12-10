# Reciprocity on fibres whose only remaining places divide H

Fix a positive squarefree $n$ coprime to 290. Use the notation and two-quadric model of [the descent](../selmer/selmer1019.md). At a primitive smooth slope $(a,b)$ put $U=a(a+b)$, $V=b(a-b)$,
$$
 H=a^2-2ab-b^2,\qquad K=H+4b^2,\qquad G=4a^2-H.
$$
Then $UK-VG=H^2$. The two equations of the covering can be written as
$$
       H u^2=-Gz^2+4nUD^2,\qquad H v^2=Kz^2-4nVD^2 .
$$
They imply $Vu^2+Uv^2=Hz^2$. Conversely the latter equation and either original equation imply the other one when $U,V,H$ are nonzero.

## Exact test at an ordinary divisor of H

Let $p$ be odd, $p\nmid nUVab$, and $e=v_p(H)>0$. The four numbers $G,K,U/V,V/U$ are square units in $\mathbf Q_p$. For the first two this follows from $G=4a^2-H$ and $K=4b^2+H$. For the ratio one can use $b^2 U-a^2 V=-abH$; reduction modulo $p$ gives the square $(a/b)^2$ for $U/V$. Put $i_p=(-1/p)$ and $j_p=(nU/p)$.

| valuation of $H$ | condition for a point of the covering over $\mathbf Q_p$ |
|---|---|
| odd | both $i_p$ and $j_p$ equal $+1$ |
| even | at least one of $i_p,j_p$ equals $+1$ |

To see the necessary conditions, first project to the two projective conics
$$
    V u^2+U v^2=H z^2,\qquad Gz^2-4nU D^2=-H u^2 .
$$
The projection of a covering point cannot have all three coordinates zero, by the other defining equation. The respective conic is insoluble exactly when $e$ is odd and its respective character $i_p$ or $j_p$ is negative. Indeed a split binary norm represents every scalar, and an unramified quadratic local norm represents precisely the scalars of even valuation. Also, when both characters are negative, reducing the two covering equations in their conic presentations forces $z,D$ and $u,v$ all to vanish modulo $p$, which is incompatible with primitive coordinates. This works at every positive valuation.

For sufficiency when $j_p=+1$, take $z=1$. Solve $Vu^2+Uv^2=H$ with $u,v\in\mathbf Z_p$. In the split case this follows by factoring the binary norm and taking factors $1,H/V$. In the unramified case $e$ is even, so one can represent the unit after division by $p^e$, then multiply both coordinates by $p^{e/2}$. Now $(K-Hv^2)/(4nV)$ is a square unit by reduction, giving $D$. The first covering equation follows.

The remaining positive case has $e=2r$, $j_p=-1$ and $i_p=+1$. Set $u=1$, $z=p^r z'$ and $D=p^r D'$. Solve $-Gz'^2+4nU D'^2=H/p^{2r}$ integrally by the unramified norm on units. Then $(Hz^2-V)/U$ is a square unit, giving $v$. This proves the table.

## One outstanding odd prime

Suppose every local place of the covering passes, apart from possible failures in a finite set $T$ of the ordinary divisors above. Hilbert reciprocity for each of the two rational conics gives
$$
       \prod_{\substack{p\in T\\v_p(H)\text{ odd}}} i_p
       =\prod_{\substack{p\in T\\v_p(H)\text{ odd}}} j_p=1 .
$$
Indeed each conic splits at all the other places, and its local invariant is precisely the odd-valuation bit just computed. In particular, if $T$ consists of one prime and $v_p(H)$ is odd, the covering is everywhere locally soluble. More generally the same conclusion holds if any other primes in $T$ have even valuation and pass the second row of the table. This conclusion asserts local solubility of a genus-one curve. An arithmetic argument about its rational points is still required to solve the original equation.

## Consequence for one irreducible polynomial

The two rational base changes in [the four-place construction](../descent/UniversalFour.md) provide, for each fixed $n$, a homogeneous irreducible octic $F(X,Y)$ and compatible open conditions on primitive parameters at finitely many primes and infinity. On that family every place outside the prescribed places and the prime divisors of $F$ passes. At primes outside the exceptional set the map is given by relatively prime integral forms on primitive parameters, and $v_p(F)$ equals $v_p(H)$ for the resulting primitive slope. Constant coefficients, resultants, the prime 2, and all primes dividing $n$ are included in the prescribed places.

Here is a reduction to the single-polynomial prime-values conjecture. Choose a primitive rational direction in the interior of the permitted real cone. By an integral unimodular change of the two base variables make it the direction $(1,0)$. Shrink the finite neighborhoods to residue classes of primitive integral pairs on which the valuations of $F$ are fixed and finite. Such pairs exist since the neighborhoods are open and the octic is nonzero. Include the primes at most 8 and those dividing the leading coefficient $F(1,0)$, prescribing at the added primes locally soluble original fibres. For additional good-model primes one may choose a parameter off the octic roots. If a small prime might have no such direction, include these small primes from the outset of the construction.

Choose a fixed nonzero integer $y_0$ satisfying the prescribed congruences for $Y$. At primes of $y_0$ outside the fixed support, $F(1,0)$ is a unit. Require the varying $X$ to be a unit at each of them. Choose $x_0$ and a positive step $M$ by CRT so that $(x_0+Mt,y_0)$ always meets the fixed conditions, is primitive at every prime of $y_0$, and has all of the required valuations at primes of $M$. After removal of the constant prime powers belonging to these fixed valuations, and choice of a sign, this gives an integer polynomial $f_n(t)$ of degree eight, positive for sufficiently large $t$. To see that division gives integral coefficients, take $M$ divisible by the product of the removed prime powers as well as the moduli specifying the open subsets. The polynomial is irreducible over $\mathbf Q$ by dehomogenizing and linearly rescaling $F$.

There is no fixed prime divisor. Its values are units at primes of $M$ by construction. Any other prime $q$ exceeds 8, divides neither $F(1,0)$ nor $M$, and the reduction has degree 8 and is not identically zero as a function. Thus Bunyakovsky's conjecture for this single $f_n$ would give an everywhere locally soluble fibre for every admissible $n$: a sufficiently large prime value introduces exactly one new divisor of $H$, of valuation one, and the two conic reciprocity laws force it to pass. This conditional conclusion supplies no bound on the dimension of the Jacobian's Selmer group.
