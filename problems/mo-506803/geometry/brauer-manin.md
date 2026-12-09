# The Brauer–Manin set for a family of diagonal quartic surfaces

Let $n$ be a positive square-free integer and set
$$
 X_n:\quad A^4+B^4+C^4=2n^2D^4\quad\subset\mathbf P^3_{\mathbf Q}.
$$
This is a smooth quartic K3 surface. A rational point necessarily has $D\ne0$, since a sum of real fourth powers can vanish only if every term vanishes.

**Proposition.** The following are equivalent.

1. $\gcd(n,290)=1$.
2. $X_n$ has points over every completion of $\mathbf Q$.
3. The full Brauer–Manin set $X_n(\mathbf A_{\mathbf Q})^{\mathrm{Br}}$ is nonempty.

More precisely, if (1) holds, then $\mathrm{Br}(X_n)/\mathrm{Br}_0(X_n)$ is cyclic of order two, where $\mathrm{Br}_0$ denotes the image of the Brauer group of the ground field. An adelic point belongs to the Brauer–Manin set exactly when its component at $2$, written in primitive $\mathbf Z_2$-coordinates and with the unique even coordinate among $A,B,C$ denoted by $C$, satisfies
$$
                     C\equiv n-1\pmod 4 .
$$
In particular, every primitive integral solution satisfies this congruence.

## Local points

For $p=5,29$, the fourth powers modulo $p$ form the respective sets $\{0,1\}$ and $\{0,1,7,16,20,23,24,25\}$. In either set only three zeros can sum to zero modulo $p$. If $p\mid n$, primitive $\mathbf Z_p$-coordinates would therefore satisfy $p\mid A,B,C$ and $p\nmid D$. This is impossible since the left side has valuation at least $4$ and the right side has valuation $2$. If $2\mid n$, fourth powers modulo $16$ are $0$ or $1$. A unit $D$ gives the impossible right side $8$ modulo $16$, and an even $D$ forces all coordinates to be even.

Assume now (1). The real point $[\sqrt n:\sqrt n:0:1]$ suffices. For an odd prime $p\ge37$ the smooth plane curve $A^4+B^4+C^4=0$ of genus $3$ has at least $p+1-6\sqrt p>0$ points over $\mathbf F_p$ by the Hasse–Weil bound. Taking $D=0$ gives a smooth point for the original equation modulo $p$, even if $p\mid n$. For the remaining odd primes other than $5,29$, the following triples serve the same purpose.

| $p$ | 3 | 7 | 11 | 13 | 17 | 19 | 23 | 31 |
|---|---|---|---|---|---|---|---|---|
| $(A,B,C)$ | $(1,1,1)$ | $(1,2,3)$ | $(1,1,5)$ | $(1,2,4)$ | $(0,1,2)$ | $(1,1,5)$ | $(1,2,9)$ | $(1,2,7)$ |

For $p=5$ or $29$, choose $r\in\{1,2\}$ and $s\in\mathbf F_p^\times$ with $n=rs^2$ modulo $p$. This is possible because $2$ is a nonsquare at both primes. For $r=1$ take $(A,B,C)=(0,1,1)$, and for $r=2$ take $(1,1,1)$ at $5$ and $(0,1,8)$ at $29$. These give the value $2r^2$ modulo $p$, so one may take $D=s^{-1}$. In all cases a nonzero entry among $A,B,C$ gives a nonvanishing partial derivative and Hensel's lemma applies.

At $2$ take $A=D=1$ and either $C=0$ or $C=2$. Then $2n^2-1-C^4$ lies in $1+16\mathbf Z_2$ and is a fourth power of a $2$-adic unit. Indeed the square map sends $1+2^k\mathbf Z_2$ onto $1+2^{k+1}\mathbf Z_2$ for $k\ge2$, by Hensel's lemma applied to $T+2^{k-1}T^2-b$ for $b\in\mathbf Z_2$. This proves (1) $\Leftrightarrow$ (2) and supplies both possible congruence classes of the even coordinate at $2$.

## The full Brauer group modulo constants

Suppose (1) holds. First take $n>1$. For this surface the group of [Ieronymou, Skorobogatov and Zarhin, Corollary 3.3](https://arxiv.org/pdf/0912.2865#page=9) is
$$
 H=\langle -1,4,-2n^2,\mathbf Q^{\times4}\rangle\subset\mathbf Q^\times .
$$
All odd valuations of elements of $H$ are even, so $3,5\notin H$. If $2$ belonged to $H$, comparison at $2$ would force the exponent of $-2n^2$ to be odd. At any odd prime dividing the square-free integer $n>1$ this gives valuation $2$ modulo $4$, a contradiction. Thus $\mathrm{Br}(X_n)=\mathrm{Br}_1(X_n)$.

For $n=1$ the preceding sufficient criterion does not apply, but the same conclusion follows from the complete classification. By [Gvirtz-Chen and Skorobogatov, Main theorem (2), p. 4](https://arxiv.org/pdf/1905.11869#page=4), nontrivial $2$-primary transcendental torsion requires equivalence to $[1,1,2,-2]$ or $[1,1,8,-8]$. Neither coefficient list contains three equal classes modulo rational fourth powers. This multiplicity is preserved by common scaling and permutation, so neither is equivalent to $[1,1,1,-2]$. For odd torsion [Ieronymou and Skorobogatov, Theorem 1.1](https://arxiv.org/pdf/1312.6255#page=2) requires $6$ or $-250$ to belong to $\langle-4\rangle\mathbf Q^{\times4}$, impossible because both have odd valuation at $2$. In fact this classification argument also works with $-2n^2$ in place of $-2$, since the multiplicity remains three and the two candidate valuations remain odd.

[Bright's thesis, Appendix A.1, case A217, printed p. 138](https://www.boojum.org.uk/maths/quartic-surfaces/thesis.pdf#page=147) gives
$$
 \mathrm{Br}_1(X_n)/\mathrm{Br}_0(X_n)\simeq\mathbf Z/2
$$
and invariant geometric Picard rank $4$. Indeed its coefficient pattern is $[1,-8c_1^2,1,1]$ with $c_1=n/2$ after permutation. The table lists no further subcases for this row. One can also check directly that the action on the lines does not shrink on specialization. Put $K=\mathbf Q(\zeta_8)=\mathbf Q(\sqrt2,i)$. The lines pair the four coordinates, and their field of definition is generated by fourth roots of the negatives of the corresponding coefficient ratios. Their joint field is $K(\sqrt{n\sqrt 2})$. Over $K$ the latter extension has degree two for every positive rational $n$. In fact if $(a+bi)^2=n\sqrt2$ with $a,b\in\mathbf Q(\sqrt2)$, then $ab=0$, so $n\sqrt2$ is a square or a negative square in this real quadratic field, impossible by its opposite signs under the two real embeddings. The lifts of each automorphism of $K$ act on $\sqrt{n\sqrt2}$ by the two choices of multiplier $\pm1$ or $\pm i$ according as $\sqrt2$ is fixed or negated. This gives the same permutation action on the lines for every such $n$.

## A quaternion and its evaluations

Write $L=2nD^2-A^2+B^2$ and $M=2nD^2+A^2-B^2$. The quaternion
$$
                        \alpha=(-2,L/D^2)
$$
extends to $X_n$ by [Bright, Lemma 2.1](https://arxiv.org/pdf/1008.0999#page=3). Indeed the auxiliary quadric $U^2+V^2+W^2-2n^2T^2=0$ has point $[-1:1:0:-1/n]$. The tangent linear form there pulls back under coordinatewise squaring to $L$, and the product of the four coefficients has square class $-2$. The denominator may be replaced by the square of any nonzero linear form. The identity
$$
                  LM=(A^2+B^2)^2+2C^4
$$
shows that the same class is given by $(-2,M/D^2)$, since the product is a norm from $\mathbf Q(\sqrt{-2})$.

At the real place $L>0$ since $A^2\le\sqrt2\,nD^2$. At an odd prime $p$ for which $-2$ is a square the class is split. Otherwise work with primitive $p$-adic coordinates. If $p$ divides both $L$ and $M$, the norm identity forces $A^2+B^2\equiv C\equiv0$ modulo $p$, while subtraction gives $A^2-B^2\equiv0$. Thus $p\mid A,B,C$ and $D$ is a unit. The equation is impossible since $v_p(2n^2)\le2$. Hence one of $L,M$ is a unit and one may divide it by the square of any unit coordinate. This gives a unit, a norm from the unramified quadratic extension. Thus the invariant vanishes at every place other than $2$.

At $2$, reduction modulo $16$ first forces $D$ to be odd and exactly two of $A,B,C$ to be odd. For the moment assume $A,B$ odd. Write
$$
 A^2=1+8a,\qquad B^2=1+8b,\qquad n^2=1+8r,\qquad C=2c .
$$
Reducing the equation modulo $32$ gives $a+b+c^4\equiv r\pmod2$. The odd unit $u=L/2$ satisfies
$$
 u\equiv n+4(b-a)\equiv n+4(r-c^4)\pmod8 .
$$
Since $2$ is a norm from $\mathbf Q_2(\sqrt{-2})$, the evaluation is split exactly if $u\equiv1,3\pmod8$. For completeness, an odd norm $x^2+2y^2$ forces $x$ a unit and $y$ integral by the different valuation parities of the summands. Conversely a unit congruent to $1$ modulo $8$ is a square, and one congruent to $3$ becomes a square on subtracting $2$. For $n\equiv1,5\pmod8$ we have $n+4r\equiv1\pmod8$, and for $n\equiv3,7\pmod8$ we have $n+4r\equiv7\pmod8$. Hence the invariant is zero exactly when $C\equiv n-1\pmod4$.

Both invariant values occur by the two $2$-adic points constructed above. This proves that $\alpha$ is nonconstant and therefore generates the quotient for every admissible $n$. Permuting $A,B,C$ preserves the nonzero class modulo constants. In fact the invariant of the difference still vanishes at every place other than $2$ by the preceding local calculation, so reciprocity for constant classes gives zero difference also at $2$. This justifies renaming the even coordinate in the criterion.

We can now choose the $2$-adic component to make all Brauer pairings vanish, which proves (2) $\Rightarrow$ (3) for every admissible $n$. Finally (3) implies (2) by definition. $\square$

## Scope

This answers the Brauer–Manin part of [MathOverflow 506803](https://mathoverflow.net/questions/506803). It also describes a restriction on weak approximation. The existence of a rational point for every admissible $n$ would follow from the conjecture that the Brauer–Manin obstruction is the only obstruction to the Hasse principle for K3 surfaces over $\mathbf Q$. That implication remains conditional. The proposition does not prove the universal existence assertion.

## Appendix. Independent verification of the Picard calculation and a restriction on fibrations

Let $t=\sqrt{n\sqrt2}$ and $\zeta=\zeta_8$. The eight automorphisms of $K(t)/\mathbf Q$ are described by
$$
 \zeta\longmapsto\zeta^k,\qquad t\longmapsto\zeta^j t,\qquad
 j\in\begin{cases}
 \{0,4\},&k=1,7,\\
 \{2,6\},&k=3,5 .
 \end{cases}
$$
Put $(X_0,X_1,X_2)=(A,B,C)$. For $p\in\{0,1,2\}$ write $\{q,r\}=\{0,1,2\}\setminus\{p\}$ with $q<r$. The lines have equations
$$
 X_p=\zeta^a tD,\qquad X_q=\zeta^b X_r,\qquad
 a\in\{0,2,4,6\},\quad b\in\{1,3,5,7\}.
$$
The action sends $(p,a,b)$ to $(p,ka+j,kb)$ with exponents taken modulo $8$.

By [Bright, Proposition 2.15, printed p. 22](https://www.boojum.org.uk/maths/quartic-surfaces/thesis.pdf#page=31), the lines generate the geometric Picard lattice $P$ integrally. Their Gram matrix has diagonal $-2$, and off-diagonal entries $1$ for intersecting lines and $0$ otherwise. To check incidence, use $tD$ as the fourth coordinate and impose both pairs of equations simultaneously. A connected component of the resulting coordinate graph permits nonzero coordinates precisely when the exponents along every cycle sum to zero modulo $8$, with signs determined by direction. The column lattice of the Gram matrix is $P$ embedded by intersection against all lines, since the intersection form is nondegenerate.

The accompanying [exact calculation](verify_picard.py) uses Python with SymPy. It gives rank $20$, discriminant $-64$, and Smith diagonal
$$
                  (1^{\times 15}, 2, 0^{\times 4})
$$
for the map $P\to P^{\oplus 8}$ sending $v$ to $((g-1)v)_g$, with $g$ ranging through the eight automorphisms. Its kernel has rank $4$. The torsion of the cokernel is $H^1(G,P)$ for $G=\mathrm{Gal}(K(t)/\mathbf Q)$. Indeed the cocycles are the kernel of the next cochain differential into a free abelian group, and their quotient by coboundaries is killed by $|G|$. This verifies $H^1(G,P)=\mathbf Z/2$ independently of the table. Inflation identifies this with $H^1(\mathbf Q,P)$ since the kernel of the Galois action has no nonzero continuous homomorphism to $P$. The Hochschild–Serre exact sequence gives the corresponding upper bound for the algebraic Brauer quotient. The nonconstant class above attains it.

### Why a different pencil does not directly give the Hasse principle by the split-fibre theorem

Let $\tau$ fix $\zeta$ and send $t$ to $-t$. This involution is the commutator of the automorphisms with $(k,j)=(7,0)$ and $(3,2)$. Its action on $P$ agrees with the geometric involution $D\mapsto-D$, since the actions agree on all lines. The computation above gives
$$
                       \operatorname{rank}P^\tau=8 .
$$
Alternatively, the quotient by this geometric involution is the degree-two del Pezzo surface obtained by adjoining $D^2$ to the projective plane with coordinates $A,B,C$. Its branch curve is a smooth plane quartic. The geometric Picard rank of a degree-two del Pezzo surface is eight, and pullback identifies its rational Picard group with the invariant subspace by the push-pull relations for the quotient.

In any genus-one fibration over $\mathbf Q$ on $X_n$, there can be at most six fibres of type $I_2$ above rational base points. Indeed, a commutator in the absolute Galois group lifting $\tau$ cannot exchange the two components of any such fibre, since their permutation group is abelian. Choose one component from each of $s$ such fibres. Their intersection matrix is $-2I_s$. The fibre class is nonzero and orthogonal to them and to itself, and the hyperplane class pairs positively with the fibre. Hence these classes span a subspace of dimension $s+2$ in $P^\tau\otimes\mathbf Q$.

The hypotheses preceding [Colliot-Thélène and Skorobogatov, Theorem 3.2, equations (7)–(12)](https://arxiv.org/pdf/2612.02859#page=10) require that every geometric singular fibre be of type $I_2$ above a rational point, with smooth fibre at infinity. On a K3 surface the Euler number is $24$, and each such fibre contributes $2$, requiring twelve rational singular fibres. This contradicts the bound of six, independently of the chosen pencil. The same argument excludes a model with just one conjugate pair of nonrational singular fibres and ten rational ones.

The product-type Kummer models in [Section 2 of the same paper](https://arxiv.org/pdf/2612.02859#page=7) also cannot be models of $X_n$ over $\mathbf Q$. A Kummer resolution defined over $\mathbf Q$, including the resolution attached to a $2$-covering, would supply a Galois-stable set of sixteen disjoint smooth rational exceptional curves. Their classes are distinct by the intersection matrix $-2I_{16}$. The involution $\tau$ would have at least eight orbits on the set, and the orbit sums would span a negative definite invariant subspace of dimension at least eight. The invariant hyperplane class of positive square would give a ninth dimension. This is impossible. These arguments concern presentations of the surface itself, including birational K3 models by minimality. They do not exclude non-birational maps from other surfaces or more general descent arguments.
