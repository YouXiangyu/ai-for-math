# A simultaneous-prime criterion for everywhere locally soluble Nakao fibres

**Scope.** Fix any squarefree $n>0$ coprime to 290. We construct one explicit arithmetic progression for a positive integer $a$ and one fixed positive integer $b$. If the five irreducible polynomials specified below are simultaneously prime then the genus-one fibre at $k=a/b$ has points over every completion of $\mathbb Q$. The construction, absence of fixed prime divisors, and implication are unconditional. Existence of the simultaneous prime values follows from [Schinzel's hypothesis H](https://www.math.univ-paris13.fr/~wittenberg/hww.pdf#page=2), which is open. Local solubility alone neither bounds the 2-Selmer rank nor supplies a rational point.

## Fibre and useful identities

Put $U=a(a+b),\,V=b(a-b)$ and

$$H=a^2-2ab-b^2,\qquad K=a^2-2ab+3b^2,\qquad G=3a^2+2ab+b^2.$$

Then $UK-VG=H^2$. In coordinates $u=A+B,\ v=A-B,\ z=C,\ D$ the fibre is the intersection of two quadrics

$$
\begin{aligned}
 (k-1)u^2+k(k+1)v^2&=(k^2-2k-1)z^2,\\
 4nD^2&=2(k-1)z^2-(2k+1)v^2-u^2.
\end{aligned}
\tag{1}
$$

Over $\mathbb Q$ and over residue fields with $2H$ invertible, elimination gives the equivalent integral model

$$
 Hu^2=-Gz^2+4nUD^2,\qquad Hv^2=Kz^2-4nVD^2. \tag{2}
$$

When $b$ vanishes in the residue field, use (2) directly as the local model over $\mathbb Z_p$. Substitution of (2) into the original equation verifies that any rational point on this fibre gives a point of $X_n$.

## The progression

Write $n=3^\delta n_0$ with $3\nmid n_0$. Use the following three cases.

| Condition | $j$ | $e$ | Condition on $a$ at 3 | $g=G/3^e$ modulo 3 |
|---|---:|---:|---|---:|
| $n_0\equiv1\bmod3$ | 2 | 1 | $a\equiv1\bmod3$ | 1 |
| $n_0\equiv2\bmod3,\ \delta=1$ | 1 | 1 | $b\equiv-3a\bmod9$ | 2 |
| $n_0\equiv2\bmod3,\ \delta=0$ | 1 | 2 | $b\equiv3a\bmod27$ | 2 |

Fix $b=2^7\cdot3^j\cdot 7^{[7\mid n]}$. In each row choose an allowed residue of $a$ modulo 27 with $3\nmid a$. At $7\mid n$ impose $a\equiv1\bmod7$.

For every prime $p\mid n,\ p\ge11$, choose $k_p\in\mathbb F_p$ satisfying

$$
 k_p(k_p^2-1)H_pG_pK_p\ne0,\qquad
 \left(\frac{-G_p H_p}{p}\right)=\left(\frac{K_p H_p}{p}\right)=1, \tag{3}
$$

where the subscript means evaluation at $(a,b)=(k_p,1)$. Prescribe $a\equiv b k_p\bmod p$. Existence is proved below. The value $\epsilon=(H/n_0)$ of the Jacobi symbol is now determined, with the empty symbol equal to 1. Impose $a\equiv1\bmod8$ if $\epsilon=1$, and $a\equiv5\bmod8$ otherwise. In particular $a\equiv1\bmod4$ and $(2/(a+b))=(2/(a-b))=\epsilon$. All congruences are compatible by CRT, with modulus $M=8\cdot27\prod_{p\mid n,\ p\ge7}p$.

Taking $a=a_0+Ms$ with $a_0>3b$ sufficiently large, demand that

$$a-b,\qquad a+b,\qquad H,\qquad K,\qquad g=G/3^e \tag{4}$$

be prime. These are pairwise nonassociate irreducible integral polynomials in $s$ with positive leading coefficients. Indeed the three discriminants before the invertible rational changes of variable and constant scaling are $8b^2,-8b^2,-8b^2$. At primes dividing $M$ the table, (3) and the choices at 2 and 7 show that none of (4) vanish. At any $p\nmid M$ take $a\equiv0\bmod p$, giving five nonzero values because $p\nmid 6b$. Thus there is no fixed prime divisor of the product, and in particular each polynomial is primitive. Take $a_0$ large enough that the five values are mutually distinct and exceed all primes dividing $6bn$ for $s\ge0$.

## The three symbols collapse to one

In the rest of the proof assume (4) are prime. At every $p\mid n_0$ relation (3) gives matching signs for $H,K,-G$. This holds also at $7\mid n$ since $b=0\bmod7$ and $-3$ is a square there. Consequently

$$ (H/n_0)=(K/n_0)=(-G/n_0)=\epsilon. $$

We need the following three Legendre symbols to be positive.

* At $H$, we have $H\equiv1\bmod8$ and $H\equiv1\bmod3$. Thus $(-n/H)=(H/n_0)$. Quadratic reciprocity gives $(U/H)=(H/a)(H/(a+b))=(-1/a)(2/(a+b))=\epsilon$.
* At $K$, we have $K\equiv1\bmod8$ and $K\equiv1\bmod3$. Thus $(n/K)=(K/n_0)$. Also $(b/K)=1$ since $(2/K)=1$ and $K\equiv a^2$ at each odd prime dividing $b$. Now $((a-b)/K)=(2/(a-b))=\epsilon$.
* At $g$, both $a$ and $a+b$ are 1 modulo 4, so $(U/g)=(g/a)(g/(a+b))=(2/(a+b))=\epsilon$. In detail the two factors are $(3^e/a)$ and $(2\cdot3^e/(a+b))$ since the denominators are prime to $3b$, and the symbols of 3 cancel since $a\equiv a+b\bmod12$. If $e=2$ then $g\equiv3\bmod8$, $\delta=0$, and $(n/g)=(-G/n_0)$. If $e=1$ then $g\equiv1\bmod8$, and
  $$(n/g)=(-G/n_0)(-3/n_0)(g/3)^\delta=(-G/n_0).$$
  Here $(-3/n_0)=(n_0/3)$, and the last equality uses the first two rows of the table.

Hence

$$(-nU/H)=(nV/K)=(nU/g)=1. \tag{5}$$

## Checking all places

**Real place.** In (2) take $D=1$ and $4nV/K<z^2<4nU/G$. This interval is nonempty by $UK-VG=H^2$ and $a>3b$.

**At 2.** Put $u=2x,\ v=2y,\ z=2s,\ D=1$. Since $128\mid b$ and $a$ is odd, (2) requires squares congruent to $n-3s^2$ and $s^2$ modulo 128. Choose $s=4,2$ respectively for $n\equiv1,5\bmod8$. For $n\equiv3,7\bmod8$ take $s^2=(n-16)/3,(n-4)/3$ respectively, each an odd 2-adic square. Both target values before perturbation are nonzero squares of valuation at most four. Perturbation by $128\mathbb Z_2$ preserves this property.

**At 3.** Here $H,K,U$ are 1 modulo 3 and $3\mid V$. If $3\nmid n$ and $n\equiv1\bmod3$, take $D=z=1$ in (2). Both right sides divided by $H$ are square units. If $3\nmid n$ and $n\equiv2\bmod3$, take $D=0,z=1$, using $G=9g$ and $g\equiv2\bmod3$. If $3\mid n$, take $z=1,u=0$ and solve $D^2=g/(4n_0U)$, a square unit by the table. Then $v^2$ is a square unit.

**At other primes dividing $n$.** Take $D=0,\ z=1$ in (2). The two right sides divided by $H$ are square units by (3) or by $b\equiv0\bmod7$ and $(-3/7)=1$ for $7\mid n$. A local point with $D=0$ is legitimate here.

**At the three quadratic primes.** At the prime $H$, use (1). Modulo $H$ one has $k(k+1)/(k-1)=k^2$, and $-1$ is a square since $H\equiv1\bmod8$. Set $v=z=1$, choose $u^2=-k^2$, and solve the second equation for $D^2=k^2/(n k(k+1))$. This is a nonzero square by (5). The derivatives in $u,D$ are independent. At $K$ take $D=1$. Since $H\equiv-4b^2\bmod K$, the second equation of (2) gives a nonzero square $v^2$ by (5). The first gives a nonsingular affine conic in $u,z$ with points over the residue field. At $g$ take $D=1$ and use $H\equiv4a^2\bmod g$ to obtain a nonzero square $u^2$ by (5). Now use the nonsingular affine conic in $v,z$. Each such conic is the complement of at most two points on a smooth projective conic with $p+1$ points, so a point exists. These points lift by the Jacobian criterion and Hensel's lemma.

**At the linear factors.** If $p\mid a$ then $p\ge5$, $p\nmid n$, and at $k=0$ the equations become $u^2=z^2,\ v^2+3z^2+4nD^2=0$. If $p=a-b$ then $v^2=-z^2,\ u^2=3z^2-4nD^2$. If $p=a+b$ then $u^2=-z^2,\ v^2=3z^2+4nD^2$. Both linear primes are 1 modulo 4. In every case the smooth conic admits a point with $z\ne0$, giving a nonsingular point of the intersection and hence a lift.

**Elsewhere.** The two diagonal quadrics in (2) have four pairwise nonproportional coefficient columns by $p\nmid 2nHKGUV$ and $UK-VG=H^2$. Their intersection is a smooth geometrically integral genus-one curve, so it has a residue-field point by Hasse's bound, and a lift.

## Existence of the good residues in (3)

Use the quadratic character $\chi$ on $\mathbb F_p$, extended by zero. For $p\ge151$ the quadratic polynomials $H,G,K$ in $k$ have discriminants $8,-8,-8$ and pairwise resultants $16,16,128$. The sum of $(1+\chi(-GH))(1+\chi(KH))$ over $k$ is at least $p-9\sqrt p-2$ by the [Weil bound](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p35/pdf/#page=4) applied to the three squarefree quartics $-GH,KH,-GK$. Removing $H^2$ costs at most two terms. Excluding the at most nine roots of $k(k^2-1)HKG$ leaves a sum at least $p-9\sqrt p-38>0$.

For the remaining primes the following pairs $(p,k_p)$ can be checked by substitution and Euler's criterion.

~~~text
11 3   13 2   17 4   19 2   23 3   31 5   37 19  41 9   43 2   47 5
53 4   59 5   61 16  67 2   71 3   73 6   79 11  83 4   89 24  97 22
101 4  103 2  107 3  109 5  113 4  127 2  131 3  137 7  139 5  149 7
~~~

## Remaining difficulty

The argument only needs that every prime dividing the last three values in (4) meet the relevant local square conditions and that the prime divisors of $a\pm b$ split in $\mathbb Q(i)$. The identities above control products of signs. They do not control individual signs when values are composite. A prime-producing theorem restricted to linear forms does not apply to the three irreducible quadratics. A result ensuring boundedly many prime factors with uncontrolled residue symbols also does not imply this criterion.
