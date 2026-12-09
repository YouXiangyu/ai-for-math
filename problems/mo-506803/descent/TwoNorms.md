# Two simultaneous norm conditions for Nakao fibres

Fix a squarefree positive integer $n$ coprime to $290$ and a finite bound $B$. Retain the notation, elementary checks at the prescribed places, and the three-case progression from [SchinzelFibres.md](../conditional/SchinzelFibres.md). Put
$$
U=a(a+b),\quad V=b(a-b),\quad
H=(a-b)^2-2b^2,\quad K=(a-b)^2+2b^2,\quad G=(a+b)^2+2a^2 .
$$

**Claim.** There are infinitely many coprime positive pairs $a>3b$ with the fibre locally soluble at every place except possibly primes $p>B$ dividing $(a-b)(a+b)H$. At every $p\nmid 6n$ dividing $K$ or $G$ the respective class $nV$ or $nU$ is a nonzero square modulo $p$, with no restriction on multiplicity.

This gives a complementary unconditional result to [OneNormReduction.md](../conditional/OneNormReduction.md). The two results construct different sets of slopes. Nonemptiness of their intersection is not proved.

## 1. Fixing compatible local twists

Take $S$ to contain the places at infinity and the prime divisors of $6n$, together with all primes up to $B$ and 5 and 7. Put $F=\mathbb Q(\delta)$ with $\delta^2=-2$ and $E=F(\sqrt{n\delta})$. This is quadratic over $F$ since $N_{F/\mathbb Q}(n\delta)=2n^2$ is not a rational square. Use the linear forms
$$
\ell_K=(a-b)-b\delta,\qquad \ell_G=(a+b)-a\delta.
$$
Their absolute norms are $K,G$. For a primitive integer pair, at a prime $p\nmid 2n$ dividing $K$ there is precisely one place $w$ above $p$ where $\ell_K$ vanishes modulo $w$. There, $\delta=(a-b)/b$ in the residue field, so $n\delta$ and $nV$ are in the same square class. The corresponding statement for $G$ uses $\delta=(a+b)/a$ and $nU$. All extensions under discussion are unramified outside $2n$.

Choose one auxiliary pair $a_*,b_*$ with $b_*=2^7 3^j7^{[7\mid n]}$ and $a_*>3b_*$ in the indicated progression, without imposing primality. It is primitive by construction. At extra primes in $S$ other than 5 avoid the zeros of $ab(a-b)(a+b)HKG$ by CRT. This is possible for $p\ge 11$ by the degree bound on the projective line, and at $p=7$ by the separate count in the linked notes. For this fixed $b_*$ the point at infinity is already one of the forbidden projective slopes, so these choices can be made just by varying $a_*$. At 5 the two quadratic norms are units for every primitive pair.

For $i=K,G$ and $w$ above $S$, prescribe the local signs $\sigma_{iw}=(\ell_i(a_*,b_*),n\delta)_w$ of the quadratic Hilbert symbol. Prescribe $+1$ at all other places of $F$. For each $i$ the prescribed signs multiply to 1. Indeed, apply Hilbert reciprocity to the actual element $\ell_i(a_*,b_*)$. Away from $S$ the product of its local symbols is respectively
$$
\left(\frac{nV_*}{K_*}\right),\qquad
\left(\frac{nU_*}{G_*/3^e}\right).
$$
Here unramified local norms give one factor of the quadratic character per unit of valuation. Both displayed Jacobi symbols are $+1$ by the reciprocity calculations in the linked progression. Those calculations are valid for composite values. At 5 the actual symbol is $+1$ because the argument is a unit.

There exist $c_K,c_G\in F^\times$ with $(c_i,n\delta)_w=\sigma_{iw}$ at all places. One justification is the [classification of quaternion algebras over number fields](https://doi.org/10.1007/978-3-030-56694-4_14). For each set of negative signs choose a quaternion algebra ramified at exactly those places. No such place splits in $E$, since the prescribed sign there was attained by a local element. The quadratic embedding criterion embeds $E$ into the algebra, which is therefore of the form $(n\delta,c_i)$. Equivalently this follows from the relative Brauer group of a cyclic extension and the local invariant exact sequence.

## 2. A strong approximation variety

Over $\mathbb Q$ impose the two $F$-valued equations
$$
N_{E/F}(X_K)=c_K\ell_K(a,b),\qquad
N_{E/F}(X_G)=c_G\ell_G(a,b),\qquad X_K,X_G\in E .
$$
There are four scalar equations, with $a,b$ linear and eliminable. The result is the affine cone over an intersection of two quadrics in $\mathbb P^7$. Over the algebraic closure, including the eliminated coordinates for clarity, the model is
$$
x_jy_j=L_j(a,b),\qquad 1\le j\le4.
$$
The four linear forms are the two conjugates of each of $c_K\ell_K,c_G\ell_G$. Their four projective zeros are distinct. The open subset above $\prod L_j\ne0$ is a torus bundle isomorphic to that base open set times $(\mathbb G_m)^4$. Every fibre has dimension four, so the complementary locus has dimension at most five. The cone is therefore geometrically irreducible of dimension six. As a generically reduced complete intersection with no embedded components it is geometrically integral.

After eliminating $a,b$, write the two relations as a $2\times4$ matrix multiplying the products $x_jy_j$. Every two columns are independent, by the complementary minors of the original coefficient matrix. A point is singular exactly when at most one block $(x_j,y_j)$ is nonzero. At such a point all products vanish. Thus the projective intersection has just eight geometric singular points. A general pencil member has all four coefficients nonzero and has rank eight, so the intersection is not a cone.

Delete the loci $a=b=0$ and $(x_j,y_j)=(0,0)$ for each $j$, taking their Galois-stable union. Each has dimension at most four. For the latter, one linear base coordinate vanishes and the other three pairs each have one degree of freedom. The result is a smooth open variety $W$. [Wei–Xu–Zhu, Theorem 1.6(iii), page 2](https://arxiv.org/pdf/2412.01144#page=2) applies and gives strong approximation on $W$ off the single rational place 5.

## 3. Adelic points, primitivity and the omitted place

At places over $S$ the prescribed signs make both right sides local norms at the chosen pair, with all four products nonzero. This supplies local points including one at the omitted place. At the finitely many extra rational primes supporting a coefficient $c_i$ or needed for a good integral model, prescribe a primitive pair avoiding all zeros as above. Such primes outside $S$ are at least 11. There, each $c_i$ is a local norm by its sign and $\ell_i$ is a unit, so these conditions give local points, even if they require denominators in $X_i$.

At all remaining primes there are integral points of the open model. For example $(a,b)=(1,0)$ has $K=1,G=3$ and the unit right sides are norms of local units. For integral models use restriction of scalars of the norm equations above, removing the same closed loci after unramified splitting. Outside the finitely many excluded primes these equations and open conditions have good reduction.

Apply strong approximation, imposing $a>3b>0$ at the real place and close enough approximation at the finitely many prescribed finite places other than 5 to preserve the chosen primitive local data. At other finite places require integral points of the open model. This ensures the base coordinates are primitive in $\mathbb Z_p^2$ for all $p\ne5$. Multiply both coordinates by a single (possibly negative exponent) power of 5 so the resulting integral pair is primitive at 5 as well. The slope and all local solubility assertions are unchanged. At 5 none of $H,K,G$ vanishes modulo 5 for a primitive pair. If a linear factor vanishes there, the linear-factor conics of the linked note lift since $-1$ is a square modulo 5. Otherwise use good reduction.

If $p$ is one of the unrestricted integral places and divides $K$, take the place $w$ with $\ell_K=0$ in its residue field. If $n\delta$ were a nonsquare there, the reduction of the local norm would be an anisotropic binary norm. Both coordinates of $X_K$ in that block would have to vanish. This is excluded by the integral open condition. Thus $nV$ is a square unit modulo $p$. The proof for $G$ is identical with $nU$. This argument covers even valuations too. The linked local checks now prove the claim. Varying the real slope in disjoint intervals in $(3,\infty)$ gives infinitely many distinct slopes.

## 4. Why the other factors remain

In $F_+=\mathbb Q(\epsilon)$ with $\epsilon^2=2$ take $\ell_H=(a-b)-b\epsilon$. At an odd prime dividing $H$ but not $n$ one wants both $-1$ and $n\epsilon$ to be squares, since $\epsilon=(a-b)/b$ and $U/V=(1+\epsilon)^2$. Two primitive norm equations over $F_+$, from $F_+(i)$ and $F_+(\sqrt{n\epsilon})$, would suffice, or a suitable primitive norm from their compositum. At $a\pm b$ one can use separate Gaussian norms for the desired stronger condition that every prime there split. Adding these to the two successful norm equations creates more than two quadrics and repeats both conjugate linear forms of $H$. The intersection-of-two-quadrics theorem does not apply to that system. Independent existence of slopes for each subsystem gives no simultaneous slope. Nor does local solubility imply a rational point on the remaining genus-one curve.

### Boundary of the linear construction

Over $\mathbb Q(\zeta_8)$ the two radicals $\sqrt{n\delta}$ and $\sqrt{n\epsilon}$ generate the same extension when $\delta=i\epsilon$, since $i$ is a square there. Strong approximation over that field alone would not force $a,b$ to be rational.

There is also a rank obstruction to adding another primitive norm on the successful cone by simply using linear functions of its eight coordinates. Over the algebraic closure the homogeneous degree-two equations of the cone are precisely the two relations among the four block products. A new nonzero linear form in $a,b$ not proportional to an existing $L_j$ therefore has every quadratic representative of the shape $\sum_j c_j x_jy_j$ with at least two nonzero $c_j$. Its matrix has rank at least four. A binary norm of linear forms splits over the algebraic closure into a product of two linear forms and has rank at most two. More general nonlinear maps and restrictions to subvarieties are not ruled out by this calculation.
