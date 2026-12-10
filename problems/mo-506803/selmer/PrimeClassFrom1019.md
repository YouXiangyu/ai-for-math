# Transferring the fixed-1019 fourth-descent certificate to prime coefficients

Here the coefficient in the **original quartic is the prime $p$ itself**. There is no fixed prime multiplier in front of $p$. This is a pointwise extension of the positive $-131/31$ certificate in [Fixed1019FourthDescent.md](Fixed1019FourthDescent.md). It does not assert disjointness from other sufficient families on other slopes.

**Prime criterion.** Let $p$ be an odd prime outside the fixed support of the following expressions. Require $p\equiv3\bmod8$, and prescribe the Legendre symbols in this table.

| $q$ | 3 | 5 | 31 | 83 | 89 | 131 | 12161 | 14083 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(p/q)$ | $-1$ | $+1$ | $-1$ | $+1$ | $+1$ | $+1$ | $+1$ | $-1$ |

At such primes all the square roots below exist modulo $p$. Define signs by the Legendre symbols of these four values:
$$
 \begin{aligned}
 D_1&=57877+2617\sqrt{89},&
 D_2&=253+6\sqrt{89},\\
 D_3&=3125377+56\sqrt{171263363},&
 D_4&=12161+6\sqrt{-3028089}.
 \end{aligned}
$$
It is sufficient that
$$
                  (D_1/p)=-1,\qquad (D_2/p)=+1,\qquad (D_3D_4/p)=-1 . \tag{1}
$$
For definiteness exclude primes dividing $2\cdot3\cdot5\cdot13\cdot29\cdot31\cdot83\cdot89\cdot131\cdot12161\cdot14083\cdot27551$. Either square root can be used independently in each occurrence. For every prime satisfying the criterion $X_p$ has an integral point with nonzero last coordinate, using [the low-corank corollary, part (i)](https://arxiv.org/pdf/2612.02859#page=6). The explicit class has natural density $1/8192$ among primes. All these primes are $2\bmod3$.

## Verification

Let $A_0=UK$, $B_0=VG$ at $(a,b)=(-131,31)$. Take $E:Y^2=X(X+A_0)(X+B_0)$ and consider its quadratic twists by $p$ and $p_0=1019$. The table and dyadic condition say exactly that $p/p_0$ is square at every bad place of $E$, also at $2$ and infinity. Clearing the two valuation bits at $p$ by the rational root images gives the same normalized Selmer space for every prime in the prescribed congruences. As in [the fixed calculation](Fixed1019FourthDescent.md), its dimension is three. A convenient basis is
$$
 C_1=(89,1),\quad C_2=(-3506667,171263363),\quad C_3=(5,60805).
$$
The target after the root translation is $\alpha=C_1+C_2$. Indeed the first basis in the fixed calculation was $(\alpha,C_2,C_3)$, with $\alpha+C_2=(89,1)$.

At $p_0$ the three pairing bits in the order $12,13,23$ are $(0,1,1)$ by the explicit tangent signs of that calculation. Here we compute which tests preserve them. Put $a=-3506667$, $b=171263363$, $c=5$, $d=60805$, $f=12161\sim cd$ and $ab\sim-3028089$ as rational square classes. The two-cocycle for the pair $C_1,C_2$ is $\chi_{89}\cup\chi_b$ and that for $C_1,C_3$ is $\chi_{89}\cup\chi_d$. The pair $C_2,C_3$ uses
$$
 \chi_a\cup\chi_d+\chi_b\cup\chi_c
 =\chi_b\cup\chi_f+\chi_{ab}\cup\chi_d .
$$
For the four decomposable terms in this order there are the following rational integral solutions of $u^2-hv^2=jw^2$:

| $h$ | $j$ | $u$ | $v$ | $w$ |
|---:|---:|---:|---:|---:|
| $89$ | $171263363$ | 57877 | 2617 | 4 |
| $89$ | $60805$ | 253 | 6 | 1 |
| $171263363$ | $12161$ | 3125377 | 56 | 27551 |
| $-3028089$ | $60805$ | 12161 | 6 | 65 |

In each row $(u,v)=1$. Outside $2hj$ the two conjugates $u\pm v\sqrt h$ cannot both have positive valuation at the same prime and their product has even valuation. Hence the dihedral cochain obtained by adjoining $\sqrt{u+v\sqrt h}$ to $\mathbf Q(\sqrt h,\sqrt j)$ is unramified outside the prescribed old support. The extra primes dividing $w$ are harmless for ramification. The norm identities give independence of the choice of square root at tested primes. At $p_0$ the roots $\sqrt h$ can be taken to be $947,947,172,463$ in order. The values of $D_i$ then have residues $904,840,565,673$ with signs $-,+,+,-$.

[Smith's Theorem 3.2 and its cochain proof](https://arxiv.org/pdf/1607.07860#page=13) now show that preserving the signs in (1) preserves the three baseline pairing bits. As in [the explicit fourth-descent argument](FourthDescentFamily.md), all the classes are locally trivial at the varying good primes after normalization. A degree-one prime ideal above $p$ divided by one above $1019$ has ideal norm exactly $(p/1019)$. No principal-ideal assumption is needed. Thus the full pairing radical is the two rational root images together with $\alpha$. Apply the cited low-corank corollary and reconstruct on the slope $-131/31$. No coordinate of a varying prime's point is used in the proof.

For the density, the ten independent characters of $-1,2,3,5,31,83,89,131,12161,14083$ generate a field of degree $1024$, and the initial local pattern fixes one Frobenius element. Write $v=\chi_{89},\ x=\chi_a,\ y=\chi_b,\ z=\chi_c,\ t=\chi_d$. These five characters are independent, by factorization in the ten generators. The three effective commutator coordinates have tensors
$$
             v\wedge y,\qquad v\wedge t,\qquad x\wedge t+y\wedge z.
$$
They are independent. Take the compositum of the full multiquadratic field and the two individual governing quadratic extensions for $D_1,D_2$, and the extension for their third **effective** cochain, the sum of the cochains for $D_3,D_4$. Equivalently the third extension over the multiquadratic field is obtained by adjoining $\sqrt{D_3D_4}$. It is Galois over $\mathbf Q$ by the cochain construction. As in the companion proof independence of the commutators forces degree eight above the multiquadratic field. The Frobenius of $1019$ lifts a base element acting trivially on all five characters $v,x,y,z,t$. All its effective commutator pairings with base elements vanish. Thus its lift is central and each of the eight effective choices has equal density. This proves $1/(1024\cdot8)$.

[The arithmetic verifier](verify_prime1019.py) checks the norm identities, base signs and independence, and tests additional input primes using only integer arithmetic. The proof uses the fixed-coefficient descent data from [the six- and eleven-fibre audit](verify_fixed_1019.py).
