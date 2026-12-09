# Conditional Selmer dimension three for every admissible nonsquare coefficient

This note uses the progression, notation and local-solubility proof of [SchinzelFibres.md](SchinzelFibres.md). All symbol computations below are deterministic. The only prime-pattern assumption used is **Schinzel's hypothesis H** for six one-variable polynomials. This hypothesis is open.

**Theorem.** Subject to this prime-pattern assumption, every squarefree $n>1$ coprime to $290$ has infinitely many slopes $k=a/b$ for which the Nakao fibre is everywhere locally soluble and the Jacobian has 2-Selmer dimension exactly three over $\mathbb F_2$. Its Selmer group is spanned by the two independent rational 2-torsion images and the class of the fibre.

**Consequence for the original problem.** Applying [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii), p. 6](https://arxiv.org/pdf/2612.02859#page=6), which uses the recent low-Selmer-corank BSD preprint, gives a rational point on each such fibre. With that cited input, Schinzel's hypothesis H implies the original assertion for every admissible $n$. The case $n=1$ has the direct witness $(1,1,0,1)$. This is a conditional mathematical argument, with no claim of a Lean proof or of an unconditional solution.

## 1. Notation and the allowed prime patterns

Write
$$
P=a+b,\quad M=a-b,\quad U=aP,\quad V=bM,\qquad
H=a^2-2ab-b^2,\quad K=a^2-2ab+3b^2,\quad G=3a^2+2ab+b^2=3^e g.
$$
Keep $b=2^7\cdot3^j\cdot7^{[7\mid n]}$ and all the congruences on $a$ from the linked note. In particular $a>3b$, $a\equiv1\bmod4$, and $(a,b)=1$. Let $S$ consist of 2, 3, and the prime factors of $n$. In the initial pattern
$$a,\ P,\ M,\ H,\ K,\ g$$
are six distinct large positive primes outside $S$.

A refinement fixes squarefree, pairwise coprime products $L_a,L_P,L_M$ of auxiliary primes outside $S$. All primes in $L_P,L_M$ are 1 modulo 4. For each auxiliary $T$ prescribe $a$ modulo $T^2$ so that the designated linear form has valuation exactly one. The other two linear forms and $H,K,g$ are then units at $T$. Indeed at $a=0,-b,b$ modulo $T$ the triples $(H,K,G)/b^2$ are respectively $(-1,3,1),(2,6,2),(-2,2,6)$. Require the six numbers
$$ a/L_a,\quad P/L_P,\quad M/L_M,\quad H,\quad K,\quad g \tag{1}$$
to be distinct large positive primes outside the fixed support. The initial pattern uses all $L_i=1$.

Each pattern is realizable infinitely often assuming hypothesis H. Take the progression modulus to include the original modulus and all the auxiliary squares. The polynomials in (1) are integral and irreducible over $\mathbb Q$, with distinct roots across the six factors. At every modulus prime the table and local choices give six units, including the designated quotient at each auxiliary prime. At any other prime $p\ge11$, at most nine residues of $a$ are forbidden. At $5$ neither $2$ nor $-2$ is a square, so no quadratic has a root. At $7$ only $H$ can have roots, giving at most five excluded residues. These checks prove primitivity and the absence of a fixed prime divisor. Positivity and distinctness are ensured by taking $a$ sufficiently large.

The local-solubility proof in the linked note remains valid after every refinement. Its reciprocity identities use the **whole** numbers $a,P,M$ as Jacobi denominators, not their primality. They are positive, 1 modulo 4 and have unchanged residues modulo $8$ and $3$. Each prime of $P,M$ is 1 modulo 4, including its remaining large prime. The local conics at primes of $a,P,M$ are unchanged. In particular at $H$ we still have $(-nU/H)=1$.

## 2. Kummer coordinates and local facts

Set
$$ A=nUK,\qquad B=nVG,\qquad A-B=nH^2,\qquad E:\ y^2=x(x+A)(x+B). $$
We use the standard full rational 2-descent coordinates $(c,d)=(x,x+A)$ modulo squares, with the third coordinate $cd$. At a zero of a factor use the product of the other two for that factor. The points $(0,0)$ and $(-A,0)$ give
$$ R_0=(AB,A),\qquad R_1=(-A,A(A-B)). $$
For the target take
$$ R_2=(-UV,nUH). $$
Indeed the two equations $cX^2+AZ^2=dY^2$ and $cX^2+BZ^2=(cd)W^2$ of the covering use representatives $c=-UV,\ d=nUH,\ cd\sim -nVH$. With $X=2nD,\ Y=v,\ W=u,\ Z=z$ they are precisely (2) of the linked note. All three classes belong to the Selmer group. They are independent, as can be seen successively at $H$ in the second coordinate, $g$ in the first coordinate, and $K$ in the first coordinate.

For reference, the local Kummer image has dimension two at each odd prime and three at 2. This follows from the open subgroup isomorphic to $\mathbb Z_p$ in $E(\mathbb Q_p)$ and the kernel of multiplication by 2 having size four. At odd primes of good reduction the image is the full unit subgroup, by the unramified Kummer description (or by checking valuations of the three differences and using dimension). Thus globally only the displayed primes, the auxiliary primes, $S$ and the sign can occur. At infinity $A>B>0$ implies $d>0$, and the real image is exactly the two possibilities with this sign, as witnessed by the identity and $R_1$.

In the following local rules, $\nu$ denotes valuation modulo 2. An expression called a square means a square in $\mathbb Q_p^\times$. All odd-prime assertions follow directly from the three factors in the equation of $E$.

* At $p\mid A$ outside $S$, $v_p(A)=1$ and $B$ is a unit with $B\sim -n$ since $A-B=nH^2$. The two local conditions are
  $$\nu(c)=\nu(d)=i,\qquad (c/d)(-n)^i\text{ is a square}.\tag{2}$$
  If $x$ is a unit or has negative valuation, $(x+A)/x$ is a square. If $x$ has positive valuation, then $x+B\sim B$, and $x,x+A$ both have odd valuation because the smaller valuation is one and their product has even valuation. The torsion values satisfy the rule as well. The resulting subspace has dimension two, giving equality.
* At $p\mid B$ outside $S$ the corresponding conditions are
  $$\nu(d)=0,\qquad d\,n^{\nu(c)}\text{ is a square}.\tag{3}$$
  Apply the preceding argument to $x,x+B$ using $A\sim n$. At $3\nmid n$ the same rule applies at 3, where $v_3(B)=j+e=3$ and $A\sim n$. To see the odd-valuation generalization, when $0<v_p(x)<v_p(B)$ the two factors $x,x+B$ have the same square class, so $A$ must be a square. In the remaining positive-valuation cases their smaller valuation is the odd integer $v_p(B)$.
* At $H$ we have $v_H(A-B)=2$ and $A,B$ units. The correct local image is
  $$ c\text{ is a square},\qquad d\text{ arbitrary}.\tag{4}$$
  Indeed $-A$ is a square since $K\equiv4b^2\bmod H$ and $(-nU/H)=1$. For $x$ close to $-A$ its class is already a square. Otherwise $x+A,x+B$ have the same square class, so $x$ is a square. The torsion images obey the same rule. Dimension proves equality. In particular this step does not use an odd valuation for $A-B$.
* For $p\mid n$ the local image is spanned by $R_0,R_1$. We have $v_p(A)=v_p(A-B)=1$ even at $3,7\mid n$, by the original progression. The two valuation vectors are independent because the second entry of $R_0$ has odd valuation and the vector of $R_1$ is $(1,0)$. All local square classes here are fixed by the progression, including $G/3^e$ at 3.
* At 2, $A\equiv n\bmod8$ and $v_2(B)=7$. The square class of $B$ is fixed by $B/128$ modulo 8, hence by the progression. Every $d$ has even valuation. For negative valuation of $x$ this follows from the parity of the product, and if $x+A$ is even with $x$ integral the other two factors are units. Torsion causes no exception. The local image is fixed throughout the progression. Explicit generators are $R_0,R_1,(5,1)$ for $n\equiv1,5\bmod8$, $R_0,R_1,(-2,1)$ for $n\equiv3\bmod8$, and $R_0,(5,1),(-6,1)$ for $n\equiv7\bmod8$. The additional pairs come from $x=5/4,-2,-6$ respectively, using the unit-square test modulo 8. In each case the displayed three vectors are independent.

We will use isotropy of each local image for
$$ \langle(c,d),(c',d')\rangle_p=(c,d')_p(d,c')_p, \tag{5}$$
where each factor on the right is a Hilbert symbol with values $\pm1$. Here this can also be checked without local duality. At odd primes equations (2) and (3) give cancellation by the unit/valuation formula for the Hilbert symbol, and (4) is immediate. At the primes dividing $n$, the pairing of $R_0,R_1$ is trivial because $(A,-A)_p=1$ and $(AB,A(A-B))_p=(B/A,1-B/A)_p=1$. The additional dyadic vectors pair trivially with the torsion vectors by $(5,u)_2=1$ for odd $u$, $(-2,3)_2=1$, $(-6,7)_2=1$, and $A(A-B)$ being a dyadic square. At infinity both second coordinates are positive. At good odd primes all entries are units.

## 3. Comparing prime patterns

In the initial pattern write an arbitrary Selmer class uniquely as
$$
 c=C a^x P^y K^z M^s g^t,\qquad
 d=D a^x P^y K^z H^w. \tag{6}
$$
All exponents lie in $\mathbb F_2$. Here $C,D$ are square classes supported on $S$ and the sign, with $D$ positive and odd. This follows from (2)–(4) and the real and dyadic rules.

First, the Selmer conditions are independent of which sufficiently large prime values in a fixed pattern are used, under relabelling the large primes. To see this for arbitrary classes in a refined pattern, use the fixed support $S'$ consisting of $S$ and all auxiliary primes. A class has the form (6) with $a,P,M$ replaced by their remaining large prime quotients and with $C,D$ supported on $S'$ and the sign. At $S'$ each large prime quotient has fixed residue modulo the odd support primes and modulo 8. At an auxiliary prime dividing its own original linear form, this uses the chosen congruence modulo its square. Hence every local test there is fixed.

At a remaining large linear prime the corresponding ratio in (2) or unit in (3) cancels the tested prime. Substituting $a=0,-b,b$ as appropriate reduces all other factors to products of fixed rational numbers involving only $S'$ and the sign. Their Legendre symbols are fixed by reciprocity since each large prime quotient has fixed residues modulo $8\prod_{p\in S',\,p\ne2}p$. At the quadratic primes there is also no hidden dependence on the actual prime values. For the **whole** linear forms the following residues determine all needed mutual symbols by reciprocity, since $a,P,M\equiv1\bmod4$ even when composite.

| modulus | $H$ | $K$ | $G$ |
|---|---:|---:|---:|
| $a$ | $-b^2$ | $3b^2$ | $b^2$ |
| $P$ | $2b^2$ | $6b^2$ | $2b^2$ |
| $M$ | $-2b^2$ | $2b^2$ | $6b^2$ |

Use $G=3^e g$, $K\equiv4b^2\bmod H$, $G\equiv4a^2\bmod H$, and $G\equiv8bM\bmod K$. To pass to linear prime quotients divide out the fixed auxiliary products, whose symbols are fixed. This verifies invariance at all places, including $H$ where only the first coordinate is tested.

## 4. One auxiliary prime drops exactly one dimension

Suppose that after some refinements every Selmer class still has the aggregate form (6), with $C,D$ supported only on the original $S$ and the sign. This holds initially. Choose a new auxiliary prime $T$ outside $S'$ and refine one of $a,P,M$ as in Section 1. Compare the old and new square-class coordinate spaces by mapping the old remaining linear prime in that position to the product of $T$ and the new remaining linear prime there, and every other generator to its namesake. This is an injective linear map. The image of any old Selmer class has the same aggregate expression (6).

At every place except the split pair, the local tests on this image are unchanged. At $S'$ this uses the unchanged residues of the aggregate quantities after removal of their fixed valuations. At the other remaining linear primes substitute the same value for $a$ as before. At $H,K,g$ use the table for whole linear forms in Section 3. In particular these comparisons never require the new prime $T$ itself to be a residue at any of those places.

At the split pair, the old class satisfies the valuation conditions automatically. Its remaining test is that a specified constant be a square. The constant, up to rational squares, is obtained from (2) or (3) by substitution in (6).

| factor split | constant tested at each prime of the pair |
|---|---|
| $a$ | $J_a=CD(-n)^x(-b)^s3^{et}(-1)^w$ |
| $P$ | $J_P=CD(-n)^y(-2b)^s2^{t+w}3^{et}$ |
| $M$ | $J_M=D n^s b^{x+y}2^{y+z+w}(-1)^w$ |

For example at $a=0$ the ratio $c/d$ discards $a,P,K$ and retains $CDM^sg^tH^w$. Substitution of $M=-b,\ g=b^2/3^e,\ H=-b^2$ gives the first row. At $P=0$ use $M=-2b,G=H=2b^2$. At $M=0$ use $a=b,P=2b,K=2b^2,H=-2b^2$.

The two Legendre signs at the split pair have product equal to the old sign. Indeed the product of the two new primes is congruent to the old remaining prime modulo 8 and all odd primes of $S$, by preservation of the original progression and division by the old auxiliary factors (units there). Each $J$ is supported on $S$ and the sign. Quadratic reciprocity therefore gives the equality of products. The old sign was positive. Thus the two new tests fail together or pass together.

Suppose some old class $y$ fails at the chosen $T$. For any new Selmer class $x'$ apply Hilbert reciprocity to its pairing (5) with the transferred $y$. All places other than the split pair contribute $+1$ by the isotropy already verified. At each member $p$ of the pair, the local contribution is $(-1)^{\nu_p(c_{x'})}$. Indeed at an $A$-side prime the two coordinates of each class have equal valuation parity. Removing the common valuation and using the odd-prime Hilbert formula, the pairing is the failure sign of the ratio test of $y$ raised to $\nu_p(c_{x'})$, times the corresponding sign of $x'$ raised to $\nu_p(c_y)$, which is $+1$. At a $B$-side prime the same identity follows using the unit second coordinates and (3).

It follows that the first-coordinate exponents of $x'$ at the two new primes are equal. The second-coordinate exponents are then equal by (2) or (3). Thus $x'$ belongs to the image of the old coordinate space. Its preimage satisfies all the old local conditions. To justify this before knowing it is an old Selmer class, use the **refined** expression of Section 3 with fixed support $S'$ and the old auxiliary products removed from the linear forms. The same substitutions compare all unchanged places. At the split pair the test is again a constant supported on $S'$ and the sign, now allowing products of the old auxiliary primes. The product of the new two primes is congruent to the old remaining prime at all of $S'$ (including where an old auxiliary factor was divided out, by preservation modulo its square). Thus the two passing signs imply the old sign passes.

Consequently the new Selmer group is exactly the image of the kernel of the single new test on the old group. The test is linear over $\mathbb F_2$ and nontrivial by the choice of $y$. The dimension drops by one, and every surviving element still has the aggregate form (6), proving the induction invariant.

## 5. There is always an available test above dimension three

By quadratic reciprocity and Dirichlet's theorem, for a nonsquare $J_a$ we can choose an arbitrarily large auxiliary prime $T$ with $(J_a/T)=-1$. For $J_P,J_M$ the same is possible with $T\equiv1\bmod4$ unless the constant belongs to $\{\pm1\}\mathbb Q^{\times2}$. Indeed a nontrivial odd prime in the squarefree part can be detected by a nonsquare residue there while imposing 1 modulo the other odd primes and 8. A factor 2 alone is detected by 5 modulo 8. A negative sign alone for $a$ is detected by 3 modulo 4.

Suppose all three tests are unavailable for a class. Then $J_a$ is a square and $J_P,J_M$ are squares up to sign. Comparing $J_a$ with $J_P$ gives

$$n^{x+y}2^{s+t+w}\in\mathbb Q^{\times2}.$$

Since $n>1$ is odd and squarefree this forces $x=y$ and $s+t+w=0$. Now $J_M$ gives $Dn^s2^{y+z+w}\in\mathbb Q^{\times2}$. Positivity and oddness of $D$ imply $D=n^s$ in square classes and $w=y+z$. Finally the exact square condition on $J_a$ determines $C$ including its sign. Thus only $x,z,t$ are free. The space of classes surviving every test has dimension at most three.

Whenever the current dimension exceeds three, Section 4 can therefore be applied. The dimension is finite and the independent $R_0,R_1,R_2$ persist for every pattern. The iteration terminates at dimension exactly three. The last pattern has infinitely many simultaneous prime values under the same hypothesis H. This proves the theorem.

## 6. One terminal prime tuple suffices

There is a stronger, unconditional finite criterion. For one fixed $n$ it suffices to find a **single** simultaneous prime tuple (1) in a progression constructed below. None of the initial or intermediate patterns needs to have a prime specialization.

Form the initial linear system on the labels of (6). At the three linear labels use the Jacobi tests $J_a,J_P,J_M$ from Section 4 with the prescribed residues of $a,P,M$ at $S$. At the other places use the local rules and the reciprocity computations of Sections 2–3. This is an abstract vector space $W_0$ defined entirely by the prescribed data. There is no appeal to prime values in defining its equations. The three formal distinguished vectors lie in $W_0$. This also follows by the residue checks above, or can be checked directly by the script. In the formal check for $R_0,R_1$, the local torsion formulas are identities in the square classes and the mutual symbols of the six labels are fixed by the table. For $R_2$ the checks are the local-solubility calculations of the linked note.

The admissible auxiliary tests of Section 5 cut $W_0$ down to the span of these three vectors. Substituting the three classes in the table gives $J_a=1$ and $J_P,J_M\in\{\pm1\}$ in square classes. Choose exactly $d=\dim W_0-3$ independent test functionals on $W_0$, each at a distinct admissible prime, by Section 5. Impose the corresponding auxiliary congruences at once. Suppose there is one actual terminal tuple.

On its actual curve, represent $W_0$ by the aggregate expressions (6), using the whole $a,P,M$. At all primes outside the three linear factors these classes satisfy the true local conditions. At each linear factor all exponents are tied. The product of the local test signs at its prime divisors is positive, by the aggregate Jacobi equation. For $y\in W_0$ write $\eta_T(y)\in\mathbb F_2$ for the failure bit of each auxiliary test. The failure bit at the remaining large prime of any linear factor is the sum of its auxiliary failure bits.

Take any actual Selmer class $x'$. For each auxiliary $T$ let $p_T$ be the large remaining prime of the same linear factor. Apply (5) and reciprocity once, on this one curve, against every $y\in W_0$. The local computation of Section 4 gives

$$
 \sum_T \big(\nu_T(c_{x'})+\nu_{p_T}(c_{x'})\big)\eta_T(y)=0
 \qquad(y\in W_0).
$$

The $\eta_T$ are independent, so every difference vanishes. The second-coordinate bits also agree by (2) and (3). Thus $x'$ has the aggregate shape and belongs to $W_0$. Since all its auxiliary tests pass, it lies in the three-dimensional kernel. Conversely the three distinguished classes are actual Selmer classes. This proves the finite criterion without any intermediate prime assumption.

The companion [symbolic_selmer.py](symbolic_selmer.py) implements the initial system and chooses independent test rows on a basis modulo the three distinguished classes. For example, run it with the arguments **33 41 1019**. The reported $a$ and step describe the final progression, the three divisors specify $L_a,L_P,L_M$, and $e$ specifies the denominator of $g$. The output is a prime-search specification. The script does not assert that simultaneous prime values have been found.

## 7. From the Selmer computation to a point

Here $\dim_{\mathbb F_2}\operatorname{Sel}_2(E)-\dim_{\mathbb F_2}E(\mathbb Q)[2]=3-2=1$. Apply [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii), p. 6](https://arxiv.org/pdf/2612.02859#page=6) with $p=2$. It gives rank one and $\mathrm{Sha}(E/\mathbb Q)[2]=0$. By the 2-descent exact sequence $R_2$ is therefore in the image of $E(\mathbb Q)/2E(\mathbb Q)$ and its covering has a rational point. The original equation forces $D\ne0$ over the reals, and denominators may be cleared.

To isolate the dependence on recent literature, [their Theorem 1.2, p. 5](https://arxiv.org/pdf/2612.02859#page=5) invokes the low-corank BSD result [OA1, Theorem 1.1] for $p=2$. The argument above takes the cited corollary as input, without independently verifying the underlying BSD manuscript. Alternatively, finiteness of the 2-primary part of $\mathrm{Sha}$ for one of the constructed fibres suffices by the nondegenerate alternating Cassels–Tate pairing. The dimension computation alone does not rule out a nontrivial divisible part of $\mathrm{Sha}[2^\infty]$.
