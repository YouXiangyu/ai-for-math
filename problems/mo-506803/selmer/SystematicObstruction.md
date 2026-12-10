# Cassels–Tate obstruction on the optimal locally soluble slope

Let $k=-137/120$. Put $S_f=\{2,3,5,7,17,29,137,193,257,467,94849\}$. Let $\mathcal A$ be the positive squarefree integers coprime to $S_f$ whose prime factors $p$ all satisfy
$$
 (p/467)=(p/94849)=1.
$$
Every $C_{n,k}$ for $n\in\mathcal A$ has points at every completion by [the local classification](OptimalLocalFamily.md). At least one half of these coefficients, in the sense of lower relative natural density when ordered by $n$, yield a fibre with no rational point. Among coefficient primes alone, a set of absolute prime density $1/8$ gives this obstruction. A concrete prime with this failure is $26647$. These assertions concern the one indicated genus-one fibre. Rational solubility of the quartic at another slope remains possible.

## Two fixed classes

Write $a_0=-467$, $b_0=94849$. Use the full-2-torsion elliptic model
$$
 E_n\colon Y^2=X(X+nUK)(X+nVG),\qquad
 U=2329,\quad V=-30840,\quad H=193^2,\quad K=b_0,\quad G=3^4\cdot467 .
$$
The classes $F_1=(a_0,1)$ and $F_2=(b_0,b_0)$ are elements of $\operatorname{Sel}_2(E_n)$ for each $n\in\mathcal A$. Their sum is $\zeta=(-GK,HK)$ in rational square classes. This is the target up to a rational 2-torsion Kummer image. At $p\mid n$ both classes are trivial because $p$ splits completely in $L=\mathbb Q(\sqrt{a_0},\sqrt{b_0})$. At every odd prime of good reduction away from $n$ their unramified localizations are in the local Kummer image. At $S_f\cup\{\infty\}$ the real and dyadic classes and the odd unit classes are checked by giving explicit local abscissae in [the local certificate](verify_persistent_classes.py). Prime $29$ is of good reduction. At $467,94849$ only the square unit class of $n$ occurs. Local quadratic-twist isomorphisms identify the Kummer pair in each tested square class of $n$.

For $n>1$ the two torsion Kummer images have independent valuation vectors at each $p\mid n$. In the coordinates $(X,X+nUK)$ the roots $0,-nUK$ give valuation parities $(0,1),(1,0)$ at $p$. The fixed classes are trivial there and independent over $\mathbb Q$, so the 2-Selmer dimension is always at least four in this family.

## The governing field and the pairing

Let $\theta=5327+71\sqrt{a_0}$. The identity
$$
 5327^2+467\cdot71^2=18^2 b_0
$$
gives a quadratic extension $M=L(\sqrt\theta)$ of $L$. Indeed a $\mathbb Q(\sqrt{a_0})$ element that becomes square in $L$ has square class $1$ or $b_0$ in $\mathbb Q(\sqrt{a_0})$. In either case its norm to $\mathbb Q$ is a square. The displayed norm excludes both cases for $\theta$. The extension $M/\mathbb Q$ is Galois and dihedral. Writing $\eta=\sqrt\theta$, lift the $a_0$-flip to $s(\eta)=18\sqrt{b_0}/\eta$ with $s$ fixing $\sqrt{b_0}$. Lift the $b_0$-flip to $t$ fixing $\eta,\sqrt{a_0}$. These are involutions whose commutator $c$ sends $\eta$ to $-\eta$. The extension is unramified outside $2,3,467,94849$, by the displayed integral norm and the discriminants of the quadratic fields.

In the two Kummer coordinates choose the corresponding $\mathbb F_2$-basis $e_1,e_2$. Then $F_1=\chi_{a_0}e_1$ and $F_2=\chi_{b_0}(e_1+e_2)$. Since $e_1$ and $e_1+e_2$ are independent, their Weil pairing is $-1$. In additive coordinates the cup cocycle is $\chi_{a_0}(\sigma)\chi_{b_0}(\tau)$. On the unique normal forms $s^i t^j c^h$ the cochain $\Gamma=h+ij$ has this coboundary. Indeed the central bit in a product adds the term $ji'$, while the coboundary of $ij$ is $ij'+ji'$. The restriction of $\Gamma$ to $\operatorname{Gal}(M/L)$ is its nontrivial character. This verifies the unramified-away-from-$S_f$ cochain used in [Smith, proof of Theorem 3.2, equations (3.2) and (3.3)](https://arxiv.org/pdf/1607.07860#page=15).

For $p\notin S_f$ splitting completely in $L$ define
$$
 \varepsilon(p)=\left(\frac{5327+71r}{p}\right),\qquad r^2\equiv-467\bmod p .
$$
The two choices of $r$ give the same symbol since the product is $18^2 b_0$, a nonzero square modulo $p$. Thus this is the common Artin sign of a place above $p$ in $M/L$. Let $\varepsilon(n)=\prod_{p\mid n}\varepsilon(p)$. Write $B_n=(-1)^{2\langle F_1,F_2\rangle_n}$ with the 2-torsion pairing viewed in $\frac12\mathbb Z/\mathbb Z$. For $n,m\in\mathcal A$ having the same local square classes at all $v\in S_f\cup\{\infty\}$, Smith gives
$$
 B_n B_m=\varepsilon(n)\varepsilon(m).                                   \tag{1}
$$
All bad primes of $E_1$ lie in $S_f$ since $UK-VG=H^2$, and the class group of $\mathbb Q$ is trivial. For the ideal in Smith's theorem choose a prime of $L$ over each $p\mid n$ and the inverse of a prime of $L$ above each $p\mid m$. Its absolute norm is $(n/m)$. The two members may have common prime factors. The Artin factors there cancel. A nonzero pairing implies $\langle\zeta,F_1\rangle_n\ne0$ by alternation of the pairing for an elliptic curve, so $\zeta$ has nonzero image in $\Sha(E_n)[2]$ and $C_{n,k}(\mathbb Q)=\varnothing$. This implication requires no conjecture about $\Sha$.

## Equidistribution

Fix $q=8\prod_{\ell\in S_f,\ \ell\ne2}\ell$ and $A=\mathbb Q(\zeta_q)$. Then $L\subseteq A$, and $M\cap A=L$ because $L$ is the maximal abelian subfield of $M$. In the compositum $MA$ each element of $\operatorname{Gal}(A/\mathbb Q)$ trivial on $L$ has two lifts, whose restrictions to $M$ are the identity and $c$. Both are central. Chebotarev gives equal frequencies for the two signs in every allowed residue class modulo $q$. For primes, the set of allowed classes has density $1/4$. On each class the choice of $B_m$ in (1) fixes a sign. Its opposite occurs half the time. This proves the absolute $1/8$ density of the displayed nonzero-pairing test.

For all squarefree integers extend $\varepsilon$ to a multiplicative function $f$ supported on $\mathcal A$, equal to zero on disallowed prime factors and on proper prime powers. For every Dirichlet character $\chi\bmod q$ the frobenian function $f\chi$ has prime mean zero. Indeed the preceding two central lifts have equal weight $\chi(p)$ and opposite $\varepsilon(p)$. [Loughran–Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228#page=12) gives $\sum_{n\le X}f(n)\chi(n)=O_q(X/\log X)$. The nonnegative squarefree indicator of $\mathcal A$ has prime mean $1/4$, hence total $\sim c X/(\log X)^{3/4}$ with $c>0$ by the same lemma. In each nonempty residue class choose $m\in\mathcal A$ there. By (1), $B_n$ differs from $\varepsilon(n)$ by a fixed sign on that class. Orthogonality followed by summing the finitely many classes gives
$$
 \#\{n\le X:n\in\mathcal A,\ B_n=-1\}
 =\tfrac12\#\{n\le X:n\in\mathcal A\}+O_q(X/\log X).
$$
Zero pairing leaves the possibility of further obstructions.

## An explicit prime

For $n_0=83047$ the covering variables
$$
 (u,v,z,D)=(2,19,847/193,13/386)
$$
satisfy $Vu^2+Uv^2=Hz^2$ and $Hu^2+Gz^2=4n_0UD^2$. Consequently $\zeta$ is in the rational Kummer image and $B_{83047}=+1$. The prime $26647$ shares its local unit square class at every finite member of $S_f$, and both primes split completely in $L$. Both are $7\bmod 8$. Their Legendre signs in the order $3,5,7,17,29,137,193,257,467,94849$ are $+,-,-,+,+,+,-,+,+,+$. The following modular data determine the sign.

| $p$ | $r$ | $5327+71r\bmod p$ | $\varepsilon(p)$ |
|---|---:|---:|---:|
| $83047$ | $29688$ | $37000$ | $+1$ |
| $26647$ | $11718$ | $11248$ | $-1$ |

Thus $B_{26647}=-1$ by (1). This proves the failure on the slope $-137/120$. The original quartic at this coefficient has the explicit integer point $(187,73,114,1)$, given by $26647=130^2+3\cdot57^2$. [Exact arithmetic certificate](verify_governing_example.py)
