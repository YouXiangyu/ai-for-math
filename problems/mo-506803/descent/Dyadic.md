# Why a second quadratic change cannot split both remaining imaginary fibres

Use the [negative quadratic base change](../density/NegativeQuartics.md), on the affine chart $r=x/y$. A natural attempt is to impose a second relation
$$ z^2=nQ(r),\qquad Q(r)=Ar^2+Br+C\in\mathbb Q[r],\quad Q\ne0 .$$
For example, this would give a further rational parameter when the displayed conic has a rational point and is smooth. We prove a restriction on this strategy that has **no coefficient-height cutoff**.

At a root $r_K$ of $K$ let $\delta=(a-b)/b$, and at a root $r_G$ of $G$ let $\delta=(a+b)/a$. In both cases $\delta^2=-2$. Write $F_K=\mathbb Q(r_K)$ and $F_G=\mathbb Q(r_G)$. The required square classes at the two roots are both represented by $n\delta$. By the [root-field computation](../density/NegativeQuartics.md) neither is square in its field. Since the quartics are irreducible, $Q$ cannot vanish at either root.

**Claim.** There is no such $Q$ for which both $n\delta$ become squares in $F_j(\sqrt{nQ(r_j)})$, for $j=K,G$. Consequently this type of quadratic change cannot remove both local splitting requirements identically. This is a statement about one construction. It gives no insoluble coefficient on the original quartic.

## Passing to one dyadic ring

A nonsquare $b$ becomes a square in $F(\sqrt c)$ exactly when $b/c$ is square in $F$, as is seen by squaring $u+v\sqrt c$. Thus both $\delta Q(r_K)$ and $\delta Q(r_G)$ would be squares. Here the common twist $n$ cancels.

Use $L=\mathbb Q_2(\zeta)$ for $\zeta$ a primitive eighth root of unity. Put $i=\zeta^2$, $\delta=\zeta+\zeta^3$. The polynomial $(1+T)^4+1$ is Eisenstein at 2, so the integer ring is $\mathbb Z_2[\zeta]$ with basis $1,\zeta,\zeta^2,\zeta^3$. The fields above embed in $L$, with
$$
 r_K^2=-9-4\delta,\qquad 3r_G^2=-11+4\delta .
$$
Indeed the approximations
$$
 r_K^{(0)}=i(169+50\delta),\qquad r_G^{(0)}=i(145+10\delta)
$$
satisfy the respective equations modulo $512$. The derivatives have $2$-adic valuation one. Hensel's lemma supplies exact roots congruent to these approximations modulo 64. Substitution recovers the required $\delta$ in the respective fields. The two fields need not be embedded compatibly over any other subfield, since $A,B,C$ are rational.

Divide $A,B,C$ by a common power of 2 until they are dyadic integers with at least one odd entry. This preserves the two local square conditions since $2=(\zeta-\zeta^3)^2$. For an integral square in $L$ its square root is integral as well. It suffices to test the coefficient residues modulo 64. Direct multiplication gives the following two vectors for $\delta Q(r_j)$.
$$
\begin{aligned}
 K:\ &(8A,-9A+23B+C,28B,-9A+41B+C),\\
 G:\ &(40A,-25A+47B+C,44B,-25A+17B+C).
\end{aligned}
$$
The square of the vector $(a,b,c,d)$ is
$$ (a^2-c^2-2bd,\ 2(ab-cd),\ b^2-d^2+2ac,\ 2(ad+bc)). $$

## The contradiction

For each square let $R,I,T$ denote its zeroth coordinate, second coordinate and the difference of its third and first coordinates. The following rules follow from the displayed square formula by reduction of $a,b,c,d$ modulo 8. These residues suffice because the quadratic cross terms have even coefficients.

* $4\mid R$ and $4\mid I$ imply all four input coefficients are even.
* $R\equiv2\bmod4$ and $4\mid I$ imply $8\mid T$.
* Under the second rule's hypotheses, if $16\mid I$ then $16\mid T$ holds precisely for $R\equiv2,14\bmod16$.

Suppose both target vectors are squares. By the first rule the two roots have even coordinates. Divide the root vectors by 2 and the target vectors by 4. For $K$, the old difference was $18B$ and the old first coordinate was $-9A+23B+C$. Both are divisible by 8, so $4\mid B$ and $A$ is odd by primitivity. The new $K$ vector has $R\equiv2A\bmod16$ and $I\equiv7B\bmod16$. The second rule gives $16\mid B$. Thus both divided vectors have $16\mid I$, and their differences $T$ coincide modulo 16 because the old differences were $18B$ and $-30B$. But their new real coordinates are $2A$ and $10A$ modulo 16, and exactly one of these is in $\{2,14\}$ for odd $A$. The last rule is contradictory.

[Dyadic.lean](Dyadic.lean) proves the integer-congruence contradiction `NakaoDyadic.incompatible` in Lean 4.33.1, including the $8^4$-entry table. The number-field reduction above is a written argument. An independent [integer check](verify_dyadic.py) tests the two Hensel seeds, the coefficient vectors and all $64^3-32^3$ primitive triples. Each individual square condition admits 256 triples and the intersection is empty. For the square table, the $32^4$ possible inputs modulo 32 suffice because adding a multiple of 32 does not change a square modulo 64.
