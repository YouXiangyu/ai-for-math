# A fixed coefficient obtained by deleting two primes in fourth descent

**Proposition.** For the explicit admissible coefficient
$$
              N=2037563=11\cdot185233
$$
the slope-three fibre has a rational point. Therefore $A_1^4+B_1^4+C_1^4=2N^2D^4$ has an integral solution with $D\ne0$. The method starts with an explicit integer point on the larger coefficient and descends by the controlled change of one Cassels-pairing bit. Neither curve has ordinary two-Selmer dimension three.

The point-existence step for the smaller coefficient uses [Colliot-Thélène and Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6) and the low-corank BSD result invoked there. The finite checks below and the fixed-field variation in [Smith, Theorem 3.2](https://arxiv.org/pdf/1607.07860#page=13) are separate from that input. No claim is made about the publication history of this example. It exceeds the previous interval through $100000$ and is outside the Eisenstein-norm family since $11\equiv2\bmod3$ divides it to the first power. Its other prime factor is $1\bmod3$, so the all-$11\bmod24$ odd-block family does not apply.

## 1. The larger point and the common classes

Write $p=13$, $q=373$, $P=185233$ and
$$
                   m=Npq=9880142987 .
$$
The slope-three parametrization in [ReversiblePairTransfer.md](ReversiblePairTransfer.md) with $(u,v)=(152,125)$ gives the explicit primitive solution
$$
                    16323^4+54323^4+116854^4=2m^2 .
$$
It lies on the real slope-three two-cover: the sum and difference of the first two coordinates and the third coordinate satisfy $z^2=u_0^2+6v_0^2,\ 4m=3u_0^2+17v_0^2$, with $D=1$. Thus the covering class and its root translate $\alpha=(-51,3)$ are in the rational Kummer image for the larger coefficient.

The primes $13,373$ have the same old unit square classes at $2,3,11,17,P$. They are both $5\bmod8$, with common odd-place signs $+,-,+,+$ respectively. At $13$ the unit bits of $72N,68N,4N$ are $0,1,1$, and $-1$ is square. The [even-pair comparison](ReversiblePairTransfer.md) therefore gives $M=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and equality of the ordinary dimensions. A common normalized basis, **literally the same square-class pairs** on both curves, is
$$
                    \alpha=(-51,3),\qquad \beta=(P,1),\qquad \gamma=(1,P). \tag{1}
$$
Indeed each class has square units at both new primes. On the large curve these three pairs together with the root images span the full five-dimensional group. To check this, its coefficients $A=72m,B=68m$ are $711370295064,\ 671849723116$. Take the following local generators and test the signed classes supported at the finite places listed.

| place | local $X$ witnesses |
|---|---|
| infinity | $-A$ |
| $2$ | $0,-A,5$ |
| $3$ | $-A,3$ |
| $11,13,17,373,P$ | $0,-A$ |

[The arithmetic certificate](verify_single_fourth_transfer.py) verifies the points and dimensions by integer arithmetic on the larger curve. The even-pair theorem then gives the same normalized basis and the same full dimension on the smaller one. No smaller-coefficient two-descent computation is used.

## 2. Pairing on the larger curve

The explicit quartic point gives $\langle\alpha,\beta\rangle_m=\langle\alpha,\gamma\rangle_m=0$. We need just one tangent calculation for $\langle\beta,\gamma\rangle_m$. The triple for $\beta$ is $(P,1,P)$, and for $\gamma$ it is $(1,P,P)$. The two relevant conics are
$$
 -BT^2-PU_1^2+PU_3^2=0,\qquad -AT^2-PU_1^2+U_2^2=0.
$$
Rational points in the displayed coordinate orders are $(0,-1,1)$ and $(-36,-47027,-36490901)$. Their primitive tangent forms are
$$
              L_2=U_1+U_3,\qquad L_3=138254688T+47027U_1-197U_2 .
$$
Cassels's tangent-plane formula gives the Hilbert product $(L_2L_3,P)_v$. The constant $P$ is square at infinity and at $2,3,11,13,17,373$. Outside the bad support primitive tangent evaluations have even valuations, by the smooth conic argument in [FourthDescentFamily.md](FourthDescentFamily.md).

At the only remaining prime, $P$, use a local point over $X=-A$ with $T=1,U_2=0$. Then $U_1^2=-A/P$ and $U_3^2=(B-A)/P$. Choose the roots congruent to $117037$ and $84281$, respectively, modulo $P$. Both lift by Hensel. The residues of $L_2,L_3$ are $16085,141740$, with square product modulo $P$. The pairing bit is therefore zero. Thus all three normalized pairing bits on the large curve are zero. In particular its rational target was provided by explicit coordinates, not by a dimension-three radical.

## 3. One bit changes on removing $13$ and $373$

For the basis (1) the three Weil cup products in the order $(\alpha,\beta),(\alpha,\gamma),(\beta,\gamma)$ are
$$
 \chi_3\cup\chi_P,\qquad
 \chi_{-51}\cup\chi_P,\qquad
 \chi_P\cup\chi_P .
$$
The following norm equations $u^2-hv^2=jw^2$ give unramified-outside-the-old-support cochains for these pairs as in [the explicit variation proof](FourthDescentFamily.md).

| $h$ | $j$ | $u$ | $v$ | $w$ |
|---:|---:|---:|---:|---:|
| $3$ | $P$ | 481 | 124 | 1 |
| $-51$ | $P$ | 403 | 296 | 5 |
| $P$ | $P$ | $P$ | 137 | 408 |

The last identity uses $P=137^2+408^2$. The last governing extension is cyclic quartic, since $h=j$; the same cochain computation still applies. Its base involution squares to the central sign. For all three rows $\gcd(u,v)=1$ and the two conjugates have product $jw^2$, giving even valuations at all odd places outside $2hj$. Thus primes dividing $w$ but not the fixed support do not introduce ramification.

Compare the twists $1,pq$ of the old curve $E_N$ in Smith's theorem. Their ratio is square at every old place. The classes (1) are in both Selmer groups; $p$ and $q$ split the minimal trivializing field for each basis pair. A prime of residue degree one above each of $p,q$ gives a fractional ideal with the required ideal norm by taking their product (or its inverse according to the order of the twists). We only need the two local Frobenius signs, computed as the Legendre symbols of $u+v\sqrt h$. The norm ensures they are independent of the square-root choice. An ambiguity from a different unramified-outside-$S$ cochain cancels between the two primes, because they have the same old local square classes.

| pair | root and radical value modulo $13$ | sign | root and radical value modulo $373$ | sign |
|---|---:|:---:|---:|:---:|
| $\alpha,\beta$ | $4,\ 2$ | $-$ | $131,\ 313$ | $-$ |
| $\alpha,\gamma$ | $1,\ 10$ | $+$ | $180,\ 344$ | $+$ |
| $\beta,\gamma$ | $3,\ 4$ | $+$ | $15,\ 42$ | $-$ |

The first two differences vanish and the third is nontrivial. The normalized pairing on the **smaller** coefficient is consequently $(0,0,1)$. Its radical is precisely $\langle\alpha\rangle$. Restoring the two rational root images gives radical dimension three even though the ordinary dimension is five. The stated low-corank corollary gives rank one and shows that $\alpha$ is represented by a rational point. This proves the proposition.

The two new primes matched at the ordinary old places but intentionally did **not** have the same fourth-order Frobenius. The nonzero correction reduced the radical dimension from five on the known larger fibre to three on the smaller fibre. A separate PARI rank attempt at the smaller coefficient printed rank bounds $[1,1]$ without rational generators. It supplied no coordinates and was not used in the proof.
