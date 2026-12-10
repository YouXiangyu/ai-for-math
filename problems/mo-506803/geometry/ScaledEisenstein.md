# An exact index test for the twists $c(t^2+3)$

Let $c$ be a positive rational number, let $t$ be an indeterminate, and put $F=\mathbf Q(t)$. Consider the smooth quartic surface
$$
                 X:\quad A^4+B^4+C^4=2c^2(t^2+3)^2D^4 .           \tag{1}
$$
Write $E=\mathbf Q(\sqrt{-3})$. An Eisenstein norm here means a nonzero rational number in $N_{E/\mathbf Q}(E^\times)$, equivalently a value $u^2+3v^2$ for rational $u,v$ not both zero.

**Theorem.** The following conditions are equivalent.

1. $c$ is an Eisenstein norm.
2. $X(F)$ is nonempty.
3. $X$ has a point over a finite odd-degree extension of $F$.
4. The index of $X$ is one.

If these conditions fail, the index is precisely two. In particular (1) admits no rational-function solution, nor any odd-degree algebraic-function solution, for $c=11,17,23$. This statement concerns the generic parameter $t$; it does not preclude rational points after specialization.

## The constructive direction

Write $c=u^2+3v^2$. Define
$$
          R=ut-3v,\qquad S=u+vt.
$$
Norm multiplicativity gives $R^2+3S^2=c(t^2+3)$. The identity
$$
               (R+S)^4+(R-S)^4+(2S)^4=2(R^2+3S^2)^2
$$
therefore gives a solution of (1) with $D=1$.

## Necessity over all finite odd-degree extensions

Let $K/F$ be finite of odd degree $e$, and suppose (1) has a projective point over $K$. Write $B$ for the regular projective integral curve over $\mathbf Q$ with function field $K$. The function $t$ gives a finite morphism $p:B\to\mathbf P^1$ of degree $e$. We do not require $B$ to be geometrically integral over $\mathbf Q$: its field of constants may be an odd-degree number field. All divisor degrees below are computed over $\mathbf Q$, namely by weighting each closed point $P$ by $[\kappa(P):\mathbf Q]$. With this convention the line bundle $M=p^*\mathcal O(1)$ has degree $e$, also when the constant field is larger than $\mathbf Q$.

Let $x,y$ be the pullbacks of the two projective coordinates, global sections of $M$ with no common zero and with $t=x/y$. Our point gives a line bundle $L$ on $B$ and global sections
$$
        A,B',C\in H^0(B,L),\qquad D\in H^0(B,L\otimes M^{-1})
$$
with no common zero and satisfying
$$
                A^4+B'^4+C^4=2c^2(x^2+3y^2)^2D^4.               \tag{2}
$$
Here $B'$ is a coordinate, distinct from the notation $B$ for the curve. To see the extension assertion, start with rational coordinates $A_0,B_0,C_0,D_0$ over $K$, and regard $D_0/y$ as a rational section of $M^{-1}$. At each closed point take the minimum of the four orders, using a local generator for $M^{-1}$. Only finitely many of these minima are nonzero. Twist all four sections by the divisor with coefficients the negatives of the minima. The resulting sections are regular and at least one is a unit in the chosen local bases. Equation (2) follows from (1) with $t=x/y$.

There is a closed point of odd degree on $B$. Indeed the pullback of any rational point of $\mathbf P^1$ is an effective divisor of degree $e$. A number field of odd degree over $\mathbf Q$ has a real embedding. In particular $B$ has a real point, so (2) and positivity show that $D$ is not the zero section. In fact $D$ does not vanish at any closed point whose residue field has a real embedding: evaluating at that embedding would force $A,B',C$ all to vanish as well. All closed points in the zero divisor of $D$ thus have even degree. Consequently
$$
                       \deg L-e=\deg \operatorname{div}_0(D)
                                           \equiv0\pmod2 .
$$
It follows that $\deg L$ is odd.

If $\ell=A+B'+C$ is not the zero section, its effective zero divisor has odd degree, so it contains a closed point $P$ of odd degree. If $\ell$ is the zero section, take any odd-degree point $P$ of $B$ as above. Set $k=\kappa(P)$ and choose a real embedding of $k$. Trivialize $M$ and $L$ at $P$. We have $x^2+3y^2>0$ at the chosen embedding and $D\ne0$. With $C=-A-B'$ the fourth-power identity is
$$
          A^4+B'^4+(A+B')^4=2(A^2+AB'+B'^2)^2 .
$$
Also $A,B'$ cannot both vanish. The two positive square roots in (2) must agree at the real embedding, and hence agree in $k$. We obtain
$$
          c=\frac{A^2+AB'+B'^2}{(x^2+3y^2)D^2}\ \in\
                          N_{k(\sqrt{-3})/k}\bigl(k(\sqrt{-3})^\times\bigr).
$$
Here $A^2+AB'+B'^2=N(A-\omega B')$ for $\omega=(-1+\sqrt{-3})/2$, and $x^2+3y^2=N(x+y\sqrt{-3})$. Rational squares are norms, so the quotient is a norm independently of the local trivializations.

Since $[k:\mathbf Q]$ is odd, $k$ and $E$ are linearly disjoint. Taking norms down the compositum $kE$ gives $c^{[k:\mathbf Q]}\in N_{E/\mathbf Q}(E^\times)$. Dividing by the rational square $c^{[k:\mathbf Q]-1}$ shows that $c$ itself is an Eisenstein norm. This proves $3\Rightarrow1$.

The implication $2\Rightarrow3$ is immediate. An index of one implies the existence of a closed point of odd degree, since a set of integers all even cannot have gcd one. Conversely a rational point gives index one. Finally $[\sqrt{c(t^2+3)}:\sqrt{c(t^2+3)}:0:1]$ always gives a point over an extension of degree at most two. This establishes the exact index in both cases. The primes $11,17,23$ are $2$ modulo $3$, so each is inert in $E$ and cannot occur to odd valuation in a norm. $\square$

## An elementary check for rational functions alone

If only condition 2 is in question, homogenize the rational functions to binary forms $A,B',C$ of degree $d$ and $D$ of degree $d-1$, cancelling common factors. The degree difference follows already in one variable from the leading terms of a sum of real fourth powers. The binary form $D$ has no real projective zero, by (2) and the absence of common zeros. Therefore $d-1$ is even. The odd-degree form $A+B'+C$ has a root over an odd-degree field unless it vanishes identically. Evaluating there, or at a rational point in the identically zero case, gives the same norm descent. Thus the impossibility has no degree cutoff.
