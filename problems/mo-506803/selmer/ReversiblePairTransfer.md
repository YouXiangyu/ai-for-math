# Removing two matching prime factors on the certifying fibre

This note gives an unconditional comparison of two-Selmer dimensions, a reversible comparison of Cassels pairings under an additional Frobenius match, a fixed numerical descent, and an example showing why independent prime progressions need not furnish such a match.

## 1. Ordinary two-descent always gives a backward inequality

Keep the notation of [SameClassProducts.md, Section 1](SameClassProducts.md). In particular fix $E_N$, the old bad support $S$, and an odd reference prime $q$ outside it. Let $p_1,p_2$ be distinct primes outside $S$ which have the same local square classes as $q$ throughout $S$. Set $W=\operatorname{Sel}_2(E_N)$ and write
$$
 \Psi:W\to\mathbf F_2^2,\qquad (\alpha,\beta)\mapsto([\alpha]_q,[\beta]_q)
$$
for evaluation of the two old signed-unit classes. Denote by $M$ the matrix in that note.

**Backward inequality.** Without any condition on $\det M$ or on the mutual symbol of $p_1,p_2$,
$$
       \dim\operatorname{Sel}_2(E_{Np_1p_2})\ge\dim\operatorname{Sel}_2(E_N). \tag{1}
$$
If the normalized quartic-covering class $(-GK,HK)$ passes the local tests at the higher coefficient, it passes them at the lower one. Thus an ordinary dimension-at-most-three certificate on the larger coefficient descends to the smaller coefficient on this same slope.

**Proof.** In the two new prime positions allow just the **same** valuation vector $v$ at both primes. At old places the two new factors cancel in square classes. At the two new primes the equations both read $Mv=\Psi(F)$ for the candidate old part $F$. Therefore this subspace has dimension
$$
 \dim W-\operatorname{rank}(W\xrightarrow{\Psi}\mathbf F_2^2/\operatorname{im}M)
          +\dim\ker M\ \ge\ \dim W .
$$
The bound follows because the quotient has dimension $\dim\ker M$. The normalized target has no new prime exponents. Old local solubility follows because $p_1p_2$ is locally square at every old place. At the other old good primes its entries are units.

If $\det M=1$ the backward inequality is an equality. The two prime equations force the new exponents at $p_1,p_2$ to agree, by invertibility of $M+[-1]_qI_2$ as shown in [the even-pair transfer](SameClassProducts.md). In this case $\Psi$ on the two old root images is an isomorphism: ordering the root at $-NA$ first and the root at zero second gives exactly the columns of $M$. This last observation will permit a fourth-descent comparison.

## 2. A fourth-descent comparison with an equal Frobenius condition

Assume $\det M=1$ and put $W_*=\ker\Psi$. Then $W$ is the direct sum of $W_*$ and the old rational root images. At the multiplied coefficient the **same actual global pairs** in $W_*$ are a complement to the new rational root images. Indeed they pass both new conditions with zero valuation vectors. They are independent of the two new roots by valuations, and the dimension equality shows they exhaust the normalized part.

Let $L$ be the compositum of the full multiquadratic old sign field with governing fields for each basis pair of $W_*$, using [Smith's Theorem 3.2](https://arxiv.org/pdf/1607.07860#page=13). Distinct choices of governing cochains give the same stated sufficient comparison. If $p_1,p_2$ are in the **same Frobenius conjugacy class** of this extension and retain the specified old unit classes, then the two Cassels pairings agree exactly on $W_*$. Indeed every member of $W_*$ is trivial at the new primes. In the minimal trivializing field of each pair we may take a degree-one prime above each of $p_1,p_2$. Their product has norm $(p_1p_2)$, as required on comparing twists $p_1p_2$ and $1$. Each Frobenius lies in the local central quadratic subgroup of the governing field, so equal conjugacy classes give equal signs, which cancel. Places in the old governing support see a square twist. Hence after adding the two trivial radical root directions on both sides, the radical dimensions coincide.

In particular, if the normalized target belongs to $W_*$ then its radical status is identical on the two curves. If it was initially not known locally soluble, its local conditions must still be checked on one side. A low-corank certificate with the target in the radical transfers in either direction. This compares rationality certified by [the low-corank corollary](https://arxiv.org/pdf/2612.02859#page=6). It does not assert equality of ranks or of rational Kummer images outside the stated certificate.

For instance, at both new fixed-$1019$ fibres in [Fixed1019FourthDescent.md](Fixed1019FourthDescent.md), the prime $q=47$ has $-1$ nonsquare, $\chi_q(-GH)=\chi_q(KH)=1$ and $\chi_q(UH)=\chi_q(VH)=-1$. These give $\det M=1$ including the common coefficient $N=1019$. Prescribing a common Frobenius in the simultaneous governing compositum yields a positive-density class of fresh primes. Any two distinct members preserve both fourth-descent certificates. One may choose a lift of the required base sign vector to the compositum even if $47$ itself was included in a ramification set, since only the old local profile of $47$ matters.

## 3. A concrete fixed positive example obtained by deletion

Take the slope $3$, so that $A=72,\ B=68,\ A-B=4$. The identity
$$
 \begin{aligned}
 x&=u^2+2uv-6v^2,\quad y=u^2-2uv-6v^2,\quad z=2(u^2+6v^2),\\
 F&=3u^4+32u^2v^2+108v^4,\qquad x^4+y^4+z^4=2F^2
 \end{aligned}
$$
is the conic parametrization of the original slope-three fibre. At $(u,v)=(8,109)$ it gives
$$
 m=3817356491=13\cdot229\cdot479\cdot2677,\qquad
        34739^4+36483^4+71350^4=2m^2 .
$$
Signs of the first two coordinates can be chosen both negative to agree with the original parametrization. In particular the larger coefficient has a directly verified solution with $D=1$.

Delete $p_1=13,\ p_2=229$, keeping the fixed coefficient
$$
                           N=1282283=479\cdot2677 .
$$
The primes $13,229$ have the same unit square classes at $2,3,17,479,2677$. At the odd places in this list their respective common quadratic characters are $+,+,-,+$, and both are $5\bmod8$. At $q=13$ the bits of $72N,68N,4N$ are respectively $0,1,1$, with $[-1]_{13}=0$. Thus
$$
                 M=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
The normalized target $(-51,3)$ is square at $13$.

Here is an ordinary two-descent certificate on the **larger** curve only. Its shifts are $A_m=274849667352,\ B_m=259580241388$. Generators of the local Kummer images come from the following rational $X$ coordinates.

| place | coordinates |
|---|---|
| infinity | $-A_m$ |
| $2$ | $0,-A_m,5$ |
| $3$ | $-A_m,3$ |
| $13,17,229,479,2677$ | $0,-A_m$ |

The [standalone check](verify_pair_transfer.py) verifies their local square conditions and group orders, computes dimension three and membership of the target on the larger coefficient, and verifies the fixed arithmetic data above. By (1), or by equality since $\det M=1$, the smaller coefficient also has its target in a Selmer group of dimension at most three. The cited low-corank corollary now gives an integral solution at $N=1282283$ with nonzero last coordinate. The cofactor contains the inert prime $479$ to the first power, so it is outside the Eisenstein-norm family. The prime $2677$ is $1\bmod3$, so this is not an application of the old all-$11\bmod24$ odd-block criterion. The smaller coefficient also exceeds the previously checked interval through $100000$. No assertion is made about its publication history.

This is an actual use of deletion from a specified larger fibre with a dimension certificate. The displayed integer coordinates belong to $m$, not to $N$. An independent coordinate search with PARI/GP for this example returned rank bounds $[1,1]$ but no rational generator at the attempted effort. The proof for $N$ above does not use that search or a coordinate-height assumption.

## 4. An arithmetic warning about product progressions and pigeonhole arguments

There is a genuine example on the very same slope with a complete bipartite incidence pattern. Fix $N=973379=1177\cdot827$, whose slope-three target is everywhere locally soluble but nonrational by [IteratedFourthDescent.md, Section 3](IteratedFourthDescent.md). At fresh primes $p$ require
$$
 p\equiv1\bmod8,\qquad (p/3)=(p/11)=(p/17)=(p/107)=1,\qquad (p/827)=-1 .
$$
Use the three radicals of [FourthDescentFamily.md](FourthDescentFamily.md). Define $\mathcal Q_0$ by their Legendre signs $(+,+,+)$, and $\mathcal Q_1$ by $(+,+,-)$. Omit the finitely many old primes or primes at which these evaluations vanish. Both classes have prime density $1/1024$: the old sign field including $\sqrt{827}$ has degree $128$, and the three commutator characters remain independent since the new generator is independent of the earlier six. All the primitive quadratic entries governing the three signs are squares at the prescribed primes, so the relevant lifts are central.

For **all** distinct $p_1,p_2$ in the union of the two classes the binary matrix $M$ is the identity. Indeed $N,72N,68N,4N$ are all nonsquare at these primes whereas $-1$ is square. The three normalized base classes $F_1,F_2,F_3$ are locally square there. By the even-pair transfer they remain precisely the normalized Selmer complement.

If $p_1,p_2$ belong to the same class, their three Artin signs cancel and the normalized pairing stays $(1,1,1)$. Thus the target has a nonzero pairing and the multiplied slope-three fibre has **no** rational point. If one lies in each class, exactly the third radical sign changes in the sum of the two Frobenius values. Only $b_{12}$ changes, giving $(0,1,1)$; its radical is the line of $\alpha=F_1+F_2$. The low-corank corollary gives a rational point on this multiplied fibre. Examples of the two prime lists start with $58897,95929,143617$ and $18913,20353,23017$ respectively. This also certifies an original quartic point for the literal fixed coefficient $973379\cdot58897\cdot18913=1084265324339219$.

Consequently, even allowing **all** choices from two infinite coordinate sets, and even matching all ordinary local signs on a fixed fibre, need not give a point before deleting the two factors. The fourth-order Frobenius match is substantive. The exclusion for $N$ and the same-class pairs concerns only slope $3$, not their full surfaces.

For a positive contrast, suppose a finite list of slopes is fixed, and every distinct unordered pair in a **single infinite set** of eligible primes gives a dimension-at-most-three certificate for $Np_1p_2$ using some slope in that fixed list. By pigeonhole an infinite subset has the same ordinary local profile at every bad place of the entire list. Any two primes in that subset are locally equal at whichever slope certifies their product. The backward inequality then gives a certificate for $N$ itself. The known density theorem does not provide this common-set/finite-slope hypothesis for every $N$.

In [ProductProgressions.md](ProductProgressions.md) the chosen supports are disjoint between tasks, while each coordinate may be given a different symbol at the same row. Increasing the number of coordinates puts no pigeonhole bound on the list of supports, because it too grows. Purely combinatorially, one distinct binary coordinate per edge can prescribe different values to its two endpoints on every edge of a complete graph of arbitrary size. The genuine bipartite example above shows the corresponding issue on an actual genus-one fibre. A proof for all coefficients would need an additional construction producing the same-profile certified pair on a specific slope (or a different route to rationality).

## 5. Several pairs and the extra cross terms

Let $s$ disjoint pairs $B_i=\{u_i,v_i\}$ of good primes be given, with the two primes in each pair locally in the same square class at all old places. Different pairs may have different profiles. For $i\ne j$ put
$$
 C_{ij}=[u_jv_j/u_iv_i],
$$
the nonsquare bit of the **Jacobi** symbol with these positive odd denominators, and put $C_{ii}=\sum_{j\ne i}C_{ij}$. This is a symmetric matrix by reciprocity, since each pair product is $1\bmod8$. For $h=\prod_i u_i v_i$ one has the unconditional bound
$$
 \dim\operatorname{Sel}_2(E_{Nh})\ \ge\
 \dim\operatorname{Sel}_2(E_N)-2\operatorname{rank}_{\mathbf F_2} C. \tag{4}
$$
In particular a low ordinary certificate descends unchanged as an upper bound for the old dimension whenever all these cross-pair Jacobi symbols are positive. Individual cross-pair Legendre symbols need not all be positive.

Indeed start with an arbitrary old Selmer pair, and use a common vector $w_i\in\mathbf F_2^2$ for its two added valuation vectors within $B_i$. Old local tests are unchanged. At each prime the two new local equations are the unit-part comparisons with the two rational torsion images, just as in (1) of [SameClassProducts.md](SameClassProducts.md). Their right sides and local constant matrices agree within each pair, since all fixed-unit symbols are equal there. The other-prime contribution at $p\in B_i$ is
$$
                   \sum_{j\ne i}[u_jv_j]_p(w_i+w_j),
$$
where the bracket is the nonsquare bit at the single prime $p$. The contribution from the companion in its own pair vanishes because the valuation vectors are equal. Subtract the two vector equations in each pair. The resulting system is $(C\otimes I_2)w=0$. Its rank is $2\operatorname{rank}C$. After retaining those equations there are only $2s$ scalar equations left, one vector equation per pair. We began with $\dim\operatorname{Sel}_2(E_N)+2s$ degrees of freedom in independent signed square classes and the new pair exponents. Subtracting the number of constraints proves (4). For $C=0$ the same normalized-target argument as in Section 1 applies.

The previously observed coefficient $154187=11\cdot107\cdot131$ and extra primes $2267,2963,3491,4019$ illustrate the role of (4). At its slope $3$ the added primes can be paired as $(2267,3491)$ and $(2963,4019)$, with identical square classes on the entire old support in each pair. The four directed cross symbols, using the first pair as prime denominators, form the matrix
$$
                \begin{pmatrix}-1&-1\\+1&-1\end{pmatrix}.
$$
Their product is negative, so $C$ has rank one. The lower bound allows a drop of exactly two. The actual dimensions in [the prior exact computation](replacement.md) drop from five to three. Thus checking that the individual local profiles occur in pairs omits a condition which can affect the conclusion. This example does not assert that $154187$ is insoluble; it has the explicit point in [FourthDescentFamily.md](FourthDescentFamily.md).

## 6. A finite ordinary congruence cannot distinguish the two higher signs

In Section 4 the individual Frobenius classes for $\mathcal Q_0,\mathcal Q_1$ differ only in the third central coordinate. By the three independent commutator tensors of [FourthDescentFamily.md](FourthDescentFamily.md), their difference is a product of commutators of Galois elements, with the prescribed $\sqrt{827}$ coordinate fixed. For any positive integer $m$, pass to the compositum with $\mathbf Q(\zeta_m)$ and lift the factors of that product. The commutators have the same required restriction on the old field and act trivially on the cyclotomic field. Consequently, whenever one of $\mathcal Q_0,\mathcal Q_1$ occurs in a reduced class modulo $m$, the other occurs there too, with the same positive density: translation by the lifted central element preserves the specified cyclotomic action. Thus additional ordinary congruences do not by themselves select the exact fourth-order match used for reversible transfer.
