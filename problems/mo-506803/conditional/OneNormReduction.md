# An unconditional prime-pattern reduction to two uncontrolled quadratic values

Keep all notation and the three-row table of [SchinzelFibres.md](SchinzelFibres.md). Fix an admissible $n$ and any bound $B$. There are infinitely many coprime positive $a,b$ with $a>3b$ for which the fibre is locally soluble at every place except possibly primes larger than $B$ dividing $H$ or $g=G/3^e$. More precisely all five of

$$a,\quad b/b_0,\quad a-b,\quad a+b,\quad K$$

can be taken to be primes, where $b_0=2^7\,3^j\,7^{[7\mid n]}$ is fixed. Also $H\equiv1\bmod8$ and the two Jacobi symbols $(-nU/H)$ and $(nU/g)$ both equal one. The prime divisors of $H$ and $g$ need not individually have the required symbols. The bound $B$ is fixed before choosing $a,b$.

Use the unconditional [Achenjang–Woo Theorem A, p. 3](https://arxiv.org/pdf/2611.16062#page=3) on prime values of independent linear forms and one imaginary quadratic norm. For the restriction to a fixed convex cone see [the proof of their Lemma 9.5, p. 38](https://arxiv.org/pdf/2611.16062#page=38) and [their application to a box inside a cone, p. 67](https://arxiv.org/pdf/2611.16062#page=67). This is a 2026 preprint. Its single quadratic slot is used for $K$. The argument below does not invoke Schinzel's hypothesis.

Choose $a_0$ by the progression in the linked note with $b=b_0$. Start with a modulus $M'$ divisible by $8\cdot27\prod_{p\mid n,\ p\ge7}p$ and by $b_0\prod_{p\mid b_0}p$. Fix $a\equiv a_0,\ b\equiv b_0\bmod M'$. This preserves all the prescribed local data and forces $b/b_0\equiv1$ at every prime divisor of the modulus. At such primes the four linear factors $a,b/b_0,a-b,a+b$ and the three values $K,H,g$ are units.

Adjoin to the modulus all further primes $p\le B$ and, by CRT, prescribe $a,b$ avoiding zeros of
$ab(a-b)(a+b)HKG$ at each of them. For $p\ge11$ at most ten points in $\mathbb P^1(\mathbb F_p)$ are excluded. At 5 neither 2 nor $-2$ is a square, so all three quadratics have no roots. At 7 only $H$ can have roots, leaving at most six excluded points. The updated residues are again denoted by $a_0,b_1$ (so $b_1$ agrees with $b_0$ at the original moduli). Write $M$ for the updated modulus.

Use independent integer variables $i,j'$ and put

$$X=a_0-b_1+Mi,\qquad Y=b_1+Mj',\qquad a=X+Y,\quad b=Y.$$

The four desired linear polynomials $X+Y,\ Y/b_0,\ X,\ X+2Y$ have integral coefficients and pairwise independent homogeneous parts. The fifth polynomial is

$$K=X^2+2Y^2=N_{\mathbb Q(\sqrt{-2})/\mathbb Q}(X+\sqrt{-2}\,Y),$$

in precisely the separated affine coordinates of Theorem A. Their product has no fixed prime divisor. This was arranged at primes dividing $M$. At any remaining $p\ge7$, at most six projective slopes are forbidden by the four linear forms and $K$, and at 5 only four slopes are forbidden. The singular series is positive. Explicitly, away from finitely many primes the number of forbidden slopes is $5+\chi_{-8}(p)$, so the normalized local factors are $1-\chi_{-8}(p)/p+O(p^{-2})$. Their product converges to a positive number by the prime number theorem in arithmetic progressions, or the Euler product for $L(1,\chi_{-8})$.

Apply the convex-region version on an expanding box with $4T<a<5T$ and $T<b<6T/5$. Every desired linear value is positive and grows proportionally to $T$. The prime-value conclusion follows either directly as in the cited application or by discarding proper prime powers in the linear von Mangoldt weights. For each fixed form there are $O(\sqrt T\log T)$ such values and $O(T)$ pairs for each, with weights $O((\log T)^4)$, negligible compared with $T^2/\log T$. Since $K$ is prime, $\gcd(a,b)=1$.

The real, 2-adic, 3-adic, and $p\mid n$ checks in the linked note are unchanged, as are the checks at $a\pm b$ and $K$. The symbol $(nV/K)=1$ still follows since $K\equiv a^2\bmod b$, including at the new prime dividing $b/b_0$. At $p\mid a$ outside the prescribed primes use the conic in that note. At $p\mid b$, $p\nmid 6n$, use $v^2=z^2,\ u^2+3z^2=4nD^2$ and choose $z\ne0$ on the smooth conic. Both lift. All remaining good primes follow from Hasse's bound. The two outstanding Jacobi identities use only reciprocity, so they remain true for composite $H,g$.

A sufficient remaining condition is that for each $p\mid H$, both $-1$ and $-nU$ are squares modulo $p$, and for each $p\mid g$, $nU$ is a square modulo $p$. The same smooth residue-field points as in the linked note work regardless of multiplicity. Knowing the two product signs, even with $H\equiv1\bmod8$, does not establish these individual conditions. This partial result makes no inference about the Selmer dimension or the global existence of a rational point.
