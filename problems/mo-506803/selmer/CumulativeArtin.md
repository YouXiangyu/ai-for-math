# Recovering an entire governing Artin product from a single relative norm stage

This note separates splitting each new prime from controlling their **product of central Frobenius signs**. It gives a pointwise fourth descent for $N=2037563$ on the original slope-three fibre using only local inputs on that fixed coefficient. The explicit $h$ or its prime factors need not be found. Another fixed coefficient shows that the resulting central product cannot be made positive at will.

## 1. Setup and the cumulative identity

Let $F,G$ be fixed two-Selmer classes of a rational elliptic curve $E$ with full rational two-torsion. In this note assume that the quartic giving the quadratic twists of the covering $F$ has biquadratic root field $L=K_F$, the minimal field trivializing $F$. Write it on a parametrized rational conic as
$$
                f(X,Y)=a\,N_{L/\mathbf Q}(X-\theta Y), \qquad
                \xi=X-\theta Y .
$$
Here the squarefree class $h$ of a rational value of $f$ makes $F$ a rational Kummer image on $E^{(h)}$. Put $K=K_{F,G}$. First assume $[K:L]=2$. Then $K=L(\sqrt g)$ for one rational signed square class $g$, since the two coordinates of $G$ are rational square classes. When several $G$'s have this **same** $K$, the single construction below applies to all of them at once.

Let $S$ include infinity, $2$, all bad places of $E$, the supports of the fixed classes and $a$, the excluded quartic/resultant primes, and the ramified rational primes in the governing fields being used. Use primitive finite representatives $(X_v,Y_v)$ with $f(X_v,Y_v)$ a nonzero square locally in all of $S$. These can be chosen when the original covering is already locally soluble there by varying away from branch points. Conversely, requiring $h$ to be locally square there cannot repair an old failure.

For these choices the Hilbert compatibility condition of [the norm-above-quartic construction](../geometry/NormAboveQuartic.md) is automatic:
$$
 \prod_{v\in S}\prod_{w\mid v}(g,\xi_v)_w
       =\prod_{v\in S}(g,N_{L/\mathbf Q}\xi_v)_v
       =\prod_{v\in S}(g,a)_v=1 .
$$
The first equality is the projection formula for Hilbert symbols with a rational first entry, and the last is reciprocity outside a support containing $2ag\infty$. Select $d\in L^\times$ as in that construction and apply strong approximation to $N_{K/L}(z)=d\xi$. At any additional integral-model or $d$ primes outside $S$ choose $\xi$ a unit avoiding the roots, for example $(X,Y)=(1,0)$ when permitted. Enlarge neighborhoods at the original places sufficiently to preserve all local Artin evaluations below. Pick the omitted prime completely split in the compositum of **all** the governing fields. The unrestricted integral open conditions imply that every divisor of $\xi$ outside these places, including one of even valuation, is selected by a primitive root direction and splits in $K/L$. As $K/\mathbf Q$ is multiquadratic, the underlying rational prime splits completely in $K$. This applies to every new odd prime factor of $h$. Both $F,G$ consequently belong to the new Selmer group, and the explicit quartic parameter makes $F$ rational on the new twist.

Let $M/K$ be a quadratic governing extension from [Smith, Theorem 3.2 and its proof](https://arxiv.org/pdf/1607.07860#page=13) for a nonconstant comparison bit. It may be chosen Galois over $\mathbf Q$ with central kernel over $K$. In particular $M/L$ is abelian of degree at most four. More specifically, choose a governing cochain $\Gamma$ with $d\Gamma=F\cup G$. Since $F$ is zero on the absolute Galois group of $L$, the restriction of $\Gamma$ there is a character. Thus over $L$ the governing compositum can be taken as the compositum of $K$ with a single quadratic character field $L(\sqrt\gamma)$, $\gamma\in L^\times$. The restriction of this character to $K$ encodes the relevant central bit. If the cup product is alternating in Smith's terminology the comparison is already constant.

For $\xi_v=X_v-\theta Y_v$, global Artin reciprocity for the principal element $\xi$ of $L$ yields the cumulative formula, in multiplicative notation,
$$
 (-1)^{\langle F,G\rangle_E}
 =\operatorname{Art}_{M/K}(\mathfrak h)
 =\left(\prod_{v\in S}\prod_{w\mid v}
           \operatorname{rec}_{M/L,w}(\xi_v)\right)^{-1}
 \ \in\operatorname{Gal}(M/K).                                      \tag{1}
$$
The Cassels pairing is written as a bit here. On the right the product indeed lies in the indicated subgroup, by projection to $K/L$ and the Hilbert compatibility just proved.

Here are the ideal details. At an unrestricted rational prime dividing $f$, the primitive base and the separable irreducible Galois quartic imply that exactly one degree-one place $w$ of $L$ sees $\xi$ vanish and its valuation is $v_p(f)$, since $a$ is a unit there. This place splits in $K/L$. Its Frobenius in $M/L$ therefore lies in the order-two subgroup $\operatorname{Gal}(M/K)$ and equals the Frobenius in $M/K$ of any chosen prime of $K$ above it. All even valuations contribute trivially. The extra $d$ or model primes outside $S$ have unit $\xi$ in unramified extensions, and the omitted place is completely split. Taking one prime of $K$ above each prime of odd valuation gives a fractional ideal $\mathfrak h$ of norm $(h)$ up to a rational ideal square, including an omitted prime if necessary. This is an ideal norm, with no requirement that $\mathfrak h$ be principal in $K$. The product of the unrestricted local Artin elements of $\xi$ gives precisely this Artin symbol. The principal-element reciprocity over $L$ supplies the inverse product in (1). Finally Smith applies with $1,h$: the four required local/structural facts are the old Selmer membership, square twist at old $S$, new-prime splitting for the two classes, and rational Kummer membership of $F$ on the new twist. The latter gives the zero pairing upstairs. A rational change of scale made only at the globally omitted split prime does not affect the identity.

In terms of the quadratic field over $L$ singled out by $\Gamma|_{G_L}$, (1) can be computed as
$$
                  \prod_{v\in S}\prod_{w\mid v}(\gamma,\xi_v)_w. \tag{2}
$$
Indeed projection to $L(\sqrt\gamma)$ identifies the nontrivial comparison bit on the kernel. If $\gamma$ belongs to a smaller quadratic subfield $L'\subset L$, one can replace this product at $v$ by the Hilbert product of $\gamma$ with $N_{L/L'}(\xi_v)$ over the places of $L'$.

## 2. What is, and is not, free in this comparison

The strong approximation theorem is used once to make all the odd primes of $h$ split in $K$. It does not also force each prime to split in $M$. This is unnecessary for (1). Two equal nontrivial central signs cancel; a single odd prime must have positive bit if the desired total is positive. The bound of three prime factors from a **different** binary sieve is not automatically available at the same parameter. If $[K_{F,G}:L]=4$, a single quadratic norm over $L$ does not make the two coordinates of $G$ locally trivial at all the new primes. Extra arithmetic would then be required.

For fixed permissible $\xi_v$ there is no independent extra sign choice in the lift $z_v$. More intrinsically $M/L$ is abelian and the displayed Artin element depends on $\xi_v$. Alternatively, two lifts of the same $K/L$ norm differ by a local norm-one element, hence by $u/\sigma u$. The product of the Hilbert characters over the conjugate places on this element cancels, since the central character is Galois invariant. When the Selmer hypotheses hold, the total in (1) is the already determined old pairing, so **all** admissible local selections give the same cumulative bit. Showing it is positive requires an argument or calculation.

There is an explicit nonzero example. On the original slope $3$, at $N=973379$ take $F=(-51,3)$ and $G=(-187,11)$. They are in the Selmer group by [the earlier certificate](IteratedFourthDescent.md). Here $L=\mathbf Q(\sqrt{-17},\sqrt3)$ and $K=L(\sqrt{11})$. Up to an interchange of cup factors by a coboundary,
$$
 \chi_{-51}\cup\chi_{11}+\chi_3\cup\chi_{-187}
             \sim\chi_{-17}\cup\chi_{33}.
$$
The relation $4^2+17=33$ gives $M=K(\sqrt{4+\sqrt{-17}})$, as in the dihedral construction in [FourthDescentFamily.md](FourthDescentFamily.md). In that note's basis, $F=F_1+F_2,\ G=F_1+F_3$ and the three old bits are $(1,1,1)$. Their pairing bit is therefore one. Every applicable norm construction in (1) on this fibre has negative cumulative sign, even though its first Hilbert compatibility condition holds. For comparison the same pair at $N=154187$ has positive cumulative sign. These statements concern the fixed fibre, not nonexistence on the whole surface.

## 3. Removing the auxiliary multiplier on a fixed positive instance

Take $N=2037563=11P$, $P=185233$, and $E_N:Y^2=X(X+72N)(X+68N)$. The three normalized classes are
$$
 F=(-51,3),\qquad G_1=(P,1),\qquad G_2=(1,P).
$$
Together with the two rational root images they span the full five-dimensional Selmer group. The [arithmetic verifier](verify_cumulative_artin.py) checks this directly on the smaller curve from local witnesses at infinity and $2,3,11,17,P$, with no larger rational point used. The other proof in [SinglePointFourthTransfer.md](SinglePointFourthTransfer.md) gave the same dimension by a reversible two-prime deletion.

Parameterize the conic of the first slope-three equation by $(u,v,z)=(x^2-6y^2,2xy,x^2+6y^2)$. Its second equation is $4N D^2=3x^4+32x^2y^2+108y^4$ before the auxiliary twist. Thus for the twist multiplier use
$$
 f(x,y)=\frac{3x^4+32x^2y^2+108y^4}{N}
       =\frac3N\,N_{L/\mathbf Q}(x-\theta y),
\quad
 L=\mathbf Q(\sqrt3,\sqrt{-17}),\quad
 \theta=\frac{\sqrt3+\sqrt{-51}}3 .
$$
The four conjugates of $\theta$ are distinct. For both comparison pairs the minimal field is the **same** $K=L(\sqrt P)$. The two governing radicals may be taken as
$$
        \gamma_1=481+124\sqrt3,\qquad
        \gamma_2=403+296\sqrt{-51}.
$$
Their norms in the displayed quadratic subfields are $P$ and $25P$. The pairs $(481,124),(403,296)$ are primitive. Thus the corresponding cochains are unramified outside the indicated places, as in the explicit dihedral computation. The two cups are $\chi_3\cup\chi_P$ and $\chi_{-51}\cup\chi_P$. Handle them simultaneously by a single $K/L$ norm, omitting a prime split completely in both governing extensions.

Put $\xi=x-\theta y$. The two norms to the smaller quadratic fields simplify to
$$
 N_{L/\mathbf Q(\sqrt3)}\xi=x^2+6y^2-\frac23\sqrt3\,xy,\qquad
 N_{L/\mathbf Q(\sqrt{-51})}\xi=x^2-6y^2-\frac23\sqrt{-51}\,xy .
$$
Take $S=\{\infty,2,3,5,7,11,17,P\}$, which includes the old bad support and all branch, coefficient and governing ramification primes. At infinity and at $2,5,7,17$ choose $(x,y)=(1,0)$. Then $f=3/N$ is locally square and $\xi=1$, so both contributions are trivial. At $3$ take $(1,1)$; $143/N$ is a square unit. Both $\gamma_i$ are square units in their respective ramified quadratic local fields since each reduces to $1$ in the residue field of order three.

At $11$ and $P$ choose $y=1$ and
$$
              x=83\bmod 11^2,\qquad x=17852924717\bmod P^2
$$
respectively. In each case the numerator of $f$ is congruent to $N$ modulo the prime squared, so $f$ is a square unit. The primes split completely in $L$. The reductions of $x$ select the single place where $\theta$ has the same residue as $x$ and $\xi$ has valuation one. At $11$ one may use the roots $5,2$ of $3,-51$ there, respectively. The two $\gamma$ values are the square units $1,5\bmod11$ at the selected place. Their conjugates are also units. Hence both local products are positive.

At $P$ the selected roots of $3,-51$ are $135941,183357$. The two $\gamma$ values on those embeddings are respectively $962,806$, both units. Each conjugate has valuation one since the two quadratic norms have valuation one. For either quadratic subfield, the norm of $\xi$ has valuation one on the selected embedding and is a unit at the conjugate embedding. Its conjugate unit residues from the two displayed norm formulas are $182664,182640$, respectively. The odd-prime Hilbert products are consequently the Legendre symbols of $962\cdot182664$ and $806\cdot182640$, both $+1$. These specific unit and valuation checks avoid any local quartic-symbol convention. At extra primes for a norm twist or an integral model choose $(1,0)$, where $\xi=1$ and $f$ is a unit. The real sign is positive. This verifies both cumulative signs in (2) as positive. Therefore
$$
                     \langle F,G_1\rangle_N=\langle F,G_2\rangle_N=0 .
$$

For completeness the last pairing is nonzero, directly on this smaller curve. Set $A=146704536,B=138554284$. For $G_1$ the triple is $(P,1,P)$, and the two conics paired with $G_2$ are $-BT^2-PU_1^2+PU_3^2=0$, $-AT^2-PU_1^2+U_2^2=0$. Rational points in these coordinate orders are $(0,-1,1)$ and $(-11,299,-185233)$. The primitive tangent forms can be taken as $U_1+U_3$ and $8712T-299U_1-U_2$. The constant $P$ in both symbols is square at the real, dyadic and all old bad places other than $P$. At $P$, take $T=1$ above $X=-A$ with $(U_1,U_2,U_3)\equiv(84224,0,47452)\bmod P$. The displayed residues of $U_1,U_3$ lift as square roots of $-A/P,(B-A)/P$. The tangent values are $131676,17424$ modulo $P$, with nonsquare product, so this one place supplies the nontrivial Hilbert sign. Good places contribute trivially as before.

The normalized alternating pairing thus has bits $(0,0,1)$ and radical precisely $\langle F\rangle$. Adding the two root images gives full radical dimension three. [Colliot-Thélène and Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6), using the recent low-corank BSD theorem cited there, gives a rational Kummer image of $F$ on the original $E_N$. This gives a point of $X_{2037563}$ with nonzero last coordinate, without knowing the auxiliary $h$ and without presuming every individual new prime splits the governing fields. This argument supplies existence, not integral coordinates on this fixed smaller coefficient.

The obstruction to a general first-point proof remains separate. One still has to produce a **single** original locally soluble fibre for a general $n$, eliminate all the required old pairings or otherwise reach a suitable radical, and check that the available normalized classes have a manageable joint trivializing field. A first relative norm compatibility by itself does not do these things.
