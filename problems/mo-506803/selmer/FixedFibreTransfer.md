# What can be transferred from one prime multiplier on a fixed fibre?

Let $A,B$ be distinct nonzero integers, $E:Y^2=X(X+A)(X+B)$ over $\mathbf Q$, and $S$ the set of places consisting of infinity, $2$, and the prime divisors of $AB(A-B)$. Write $E^{(p)}$ for the curve with coefficients $pA,pB$. The Kummer coordinates below are $c=X,d=X+A$ for $E$, and the corresponding two translated factors for a twist. At a root one uses the derivative convention. All groups and dimensions in this note are over $\mathbf F_2$.

## 1. A completely invisible multiplier increases the dimension by two

**Proposition.** If $p$ is an odd prime outside $S$ and a square in $\mathbf Q_v$ for every $v\in S$, then in the global pairs of square classes
$$
 \operatorname{Sel}_2(E^{(p)})=
 \operatorname{Sel}_2(E)\ \oplus\ \langle (p,1),(1,p)\rangle. \tag{1}
$$
There are infinitely many such primes, for example by Dirichlet in the class $1$ modulo $8\prod_{q\in S,\ q>2}q$.

**Proof.** Every signed $S$-unit square class is a square at $p$. This follows by quadratic reciprocity from $p\equiv1\bmod8$ and the fact that $p$ is square at the odd finite places of $S$. The local images at $S$ agree via the square twist isomorphism, including at the roots. At $p$, the two root images of the new twist have classes
$$
 (AB,pA),\qquad (-pA,A(A-B)),
$$
so they are $(1,p),(p,1)$ locally and span the local image. At all other primes the unit pairs are exactly the local image by good reduction. Thus all old Selmer classes and both extra displayed classes satisfy every local test. Conversely remove the two $p$ exponents of a new class. Its remaining pair is supported at the old places, passes the identical old tests there, and is unramified elsewhere. This proves the direct sum.

In particular such a twist always has dimension at least four, even when the old covering has a rational point. A dimension-three certificate for the multiplied coefficient cannot be made invisible at the entire bad support of the very same certifying fibre. Density one for multiplied coefficients in each fixed progression therefore does not supply this mechanism.

## 2. Exact minimum number of changed local signs

We give a stronger statement which includes any of the three root collisions in a quartic-pencil fibre. More generally, allow any finite set $L$ of odd primes in $S$ at which a single pair of the three roots coalesces and the third root remains separate modulo the prime. Take $p$ to be a square at $S\setminus L$ and prescribe its square or nonsquare **unit** class independently at each prime in $L$. Such choices are all realizable by CRT and Dirichlet. The selected subset $J\subset L$ denotes those nonsquare choices.

Put $T_q=\mathbf Q_q^\times/\mathbf Q_q^{\times2}$ and $U_q\subset T_q$ its unit subgroup. Denote by $V_{q,0},V_{q,1}\subset T_q^2$ the local Kummer images on the two sides. Both have dimension two for an odd prime, are isotropic for the nondegenerate Hilbert pairing
$$
 \langle(c,d),(c',d')\rangle_q=(c,d')_q(d,c')_q
$$
in multiplicative notation, and their intersection $C_q$ has dimension one. In coordinates adapted to the three possibilities the common lines are
$$
\begin{array}{c|c}
q\mid A,\ B\text{ a unit} & (u,u),\ u\in U_q\\
q\mid B,\ A\text{ a unit} & (u,1),\ u\in U_q\\
q\mid A-B,\ A\text{ a unit} & (1,u),\ u\in U_q .
\end{array} \tag{2}
$$
Indeed at an odd collision valuation a nonsquare-unit twist toggles the unit sign charged to an odd colliding-coordinate exponent. The common classes are those with even exponent. At an even collision valuation one local image permits any colliding exponent with square ratio and the other is the full group of unit pairs. Their intersection is the same line. This follows directly from [the odd-place collision rules](../density/Projection.md) by translating or permuting the three roots. For the third row, the colliding coordinates are $d,cd$, whose ratio is $c$.

Let $W_0=\operatorname{Sel}_2(E)$. Define a linear map
$$
 \Phi:W_0\longrightarrow\bigoplus_{q\in L}V_{q,0}/C_q
$$
by local restriction, and let $K=\ker\Phi$. Write $\Phi_q$ for its individual coordinates; identifying the one-dimensional target with $\mathbf F_2$ is unique.

**Theorem.** Among all choices of $p$ specified above the minimum of $\dim\operatorname{Sel}_2(E^{(p)})$ is $2+\dim K$. Among the subsets $J$ attaining this minimum the least possible cardinality is $\operatorname{rank}\Phi$. The minimizers of that least cardinality are precisely the sets for which the functionals $\{\Phi_q:q\in J\}$ form a basis of the span of all the $\Phi_q$ on $W_0$. This is an equality for every fixed curve. No distribution conjecture on the factors of $AB(A-B)$ is used.

**Proof.** For a twist indexed by $J$, remove both $p$-valuation bits by the two root images, whose valuation vectors are $(0,1),(1,0)$ at $p$. The normalized space $W_J$ consists of pairs supported only on $S$, with local image $V_{q,{\bf1}_{q\in J}}$ at $q\in L$ and the old image at $S\setminus L$. No extra condition at $p$ is needed. Pair any candidate satisfying those tests with each of the two rational root images of the twisted curve. Away from $p$ local isotropy makes both pairings trivial. At $p$ the two root valuation vectors test separately the unit symbols of the two entries of the candidate. Hilbert reciprocity makes them both square, exactly the necessary local condition. Consequently the total twisted dimension is $2+\dim W_J$. For $J=\varnothing$ this normalized description is just $W_0$.

If $q\notin J$ and some $y\in W_J$ restricts outside $C_q$, then
$$
 W_{J\cup\{q\}}=\{x\in W_J:x_q\in C_q\}. \tag{3}
$$
For any $x$ in the left side, reciprocity for the global square-class pairs $x,y$ gives $\langle x_q,y_q\rangle_q=1$, since all unchanged places have isotropic common images and all other odd places have unit pairs. The pairing between $V_{q,1}/C_q$ and $V_{q,0}/C_q$ is nondegenerate. This follows because both local subspaces are Lagrangian and their intersection has codimension one in each. Thus $x_q\in C_q$, proving both inclusions in (3).

Take any basis subset of indices and switch them in arbitrary order. Independence ensures that each next functional is nonzero on the simultaneous kernel of the preceding ones. Equation (3) proves inductively that the normalized space after these switches is precisely $K$. Conversely, $W_J$ always contains the intersection of the kernels on $W_0$ for $q\in J$. This contains $K$ and can equal $K$ only if the corresponding functionals span. These facts prove all assertions.

For a prescribed starting sign assignment one may use exactly the same proof with its normalized space and common lines. For example, if a covering is locally soluble there and its class lies in the common lines at the flexible places, switching those signs preserves its local solubility. The least switch count needed to reach the smallest normalized dimension then equals the starting dimension minus the dimension of its common-line kernel.

## 3. Consequences for the Nakao pencil

Take $A=nUK,B=nVG,A-B=nH^2$ in [the pencil notation](../density/Projection.md) and $\alpha=(-GK,HK)$. At an odd prime $q\nmid n$ dividing only one of $a,b,a+b,a-b$, away from $2,3$, the entries of $\alpha$ are units. At a prime of $a+b$ or $a-b$ suppose also that $-1$ is square, as on the negative base change. Substitution gives $\alpha_q\in C_q$ in every case. Thus changing **only** such linear signs cannot repair an initially failed nonlinear place.

When $\alpha$ is locally soluble and the flexible-prime kernel is exactly $\langle\alpha\rangle$, the minimum twisted dimension is three. The minimum number of nonlinear-preserving linear sign changes required to reach that dimension is precisely $\dim\operatorname{Sel}_2(E)-1$. In particular the existence of a dimension-three companion with at most two such sign changes would imply $\dim\operatorname{Sel}_2(E)\le3$. The low-corank result in [Colliot-Thélène–Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6) would then give a point on the original covering. The stated kernel hypothesis is not an assertion that a slope with these properties exists for every $n$.

There is a different, unconditional bounded conclusion from the [six-place estimate](../density/MarkedSieve.md). On each of the primitive negative-base slopes it supplies, adjust the unit twist sign at precisely the failed primes of $H,K/9,G$, at most six, keeping every other old place square. Each adjustment repairs $\alpha$ there. At $K$ or $G$ of odd order it toggles the required sign. At even order a failure can occur only in the split image when the candidate is a pair of units, so the nonsplit image of all unit pairs repairs it. At $H$ every prime is $1\bmod4$. Odd-order failures are repaired by switching to the split image $c=1$, and even-order primes already pass. At the new prime the normalized target then passes automatically by the two torsion pairings. Consequently there are infinitely many prime multipliers making the covering on this **same** slope everywhere locally soluble, with at most six discrepancies on the entire old support. Fewer discrepancies cannot fix a failed place left unchanged. This statement supplies local solubility on a twist, without a dimension-three assertion there or a point on the unmultiplied surface.

## 4. The quadratic traces of rational points on multiplied coefficients

Let the rational slope be fixed. Its genus-one fibre $C_n$ has equations
$$
 Hu^2=-Gz^2+4nU D^2,\qquad Hv^2=Kz^2-4nV D^2.
$$
Forget $D$. The image is the fixed smooth conic
$$
 Q: V u^2+U v^2=H z^2.
$$
The projection $\pi:C_n\to Q$ has degree two and involution $D\mapsto-D$. For any nonsquare $t>0$ and rational point of $C_{nt}$, the point $P$ obtained by replacing $D$ by $\sqrt t D$ lies on $C_n$ over $\mathbf Q(\sqrt t)$. The original positive quartic ensures $D\ne0$. Its conjugate is obtained by negating $D$, so
$$
 P+\overline P=\pi^*(q),\qquad q\in Q(\mathbf Q).
$$
If any such twist exists, $Q$ has a rational point and hence is a projective line. It follows that the trace divisors obtained from **all** multipliers on this fixed fibre are linearly equivalent over $\mathbf Q$. Subtracting two of them gives the zero element of the Jacobian, even for distinct or linearly disjoint quadratic fields.

On the Jacobian itself the related statement is linear. A rational point on $E^{(t)}$ gives a point on $E(\mathbf Q(\sqrt t))$ satisfying $\overline P=-P$. In the rational Mordell–Weil vector space of a compositum of quadratic fields these points belong to nontrivial character eigenspaces. Their rational linear combinations have zero intersection with the invariant subspace, even allowing integral division up to torsion. This argument concerns the given group law and trace construction, without excluding other geometric correspondences or unrelated arithmetic choices.
