# Why extra split rows can enlarge the kernel at a fixed coefficient

This complements [BoundedDefect.md](BoundedDefect.md). All its notation and progression choices are retained. Arbitrarily many extra split primes on the $a$ side can be prescribed without disturbing any earlier congruence. They give an obstruction to a uniform assertion that adding more tests by itself can force dimension three.

**Proposition.** Fix an admissible squarefree $n>1$, any cutoff $B_0$, and any nonnegative integer $s$. There are infinitely many primitive slopes passing the covering tests at the fixed places of [BoundedDefect.md, Sections 1–2](BoundedDefect.md), with the same bound of $19$ additional local primes to test, but with
$$
 \dim\operatorname{Sel}_2(E)\ \ge\ 2+s-19.
$$
If a slope in this family passes all local tests, the bound improves to $3+s-19$. Under Schinzel's hypothesis H there are infinitely many slopes in this very progression with the covering everywhere locally soluble and the exact dimension $3+s$.

**Proof.** After the fixed choices of Sections 1–2 there, take $s$ further distinct primes $Q_i$ outside the old support, each $1$ modulo $8$ and every odd prime of $\mathcal S$. Dirichlet's theorem gives these choices. Prescribe $v_{Q_i}(a)=1$ by CRT modulo $Q_i^2$, and include their product in the fixed divisor $L_a$. The primes are in $I$ because $-n$ is a square, so the aggregate signs in (2) of that note are unchanged. No other polynomial factor vanishes at them, and local solubility is automatic at primes of $a$. The product of six quotients is again a squarefree degree-nine polynomial with six irreducible factors and no fixed prime divisor. Thus the very same [Booker–Browning theorem](https://arxiv.org/pdf/1511.00601#page=2) supplies infinitely many squarefree residual products with at most $25$ prime factors. The reduction to at most $19$ further local tests applies without change.

In the matrix $R$ of [Projection.md](Projection.md), every added row is zero on $\mathcal S$. Furthermore each row vanishes on the three **whole** square classes $M,g,h$. Indeed reduction at $a=0$ gives
$$
 M=-b,\qquad g=b^2/3^e,\qquad h=-b^2/E_0
$$
modulo $Q_i$, and all prime factors of $b,3,E_0$ are in $\mathcal S$. The block of the added rows on the primes of $M$ therefore has rank at most $\omega(M)-1$, and similarly for $g$. For $h$ it has rank at most $\omega(h)-1$ as well. If all these columns occur this follows from the whole-class relation. If some do not occur, it follows already from the column count. Hence the submatrix of the $s$ added rows has rank at most
$$
 \omega(M)+\omega(g)+\omega(h)-3\le e_{\rm mov}\le19 .
$$
Its left kernel therefore has dimension at least $s-19$. Extending such dependencies by zero on all other rows embeds them in the projection kernel $D$ by the exact identity $D\simeq\ker R^{\mathsf T}$. The projected torsion vectors $B,-n$ are independent by the prime support of $g$, and if the covering passes all local tests the third projected vector is independent by the support of $h$. This proves both unconditional bounds, including the conditional implication for an individual locally soluble member.

For the last assertion only, assume Schinzel's hypothesis H and require the six varying quotients to be prime. Its admissibility was checked above. Then $e_{\rm mov}=0$ and all local tests pass by reciprocity. Each of $\alpha,\pi,\kappa$ contributes no row by its negative aggregate sign. Thus $|I|=m+s$, $|\mathcal B|=m+3$ and the rank of $R$ is exactly $m$: the original $m$ rows are independent and all extra rows vanish. The three independent projected classes exhaust the projected space and are in the radical. The dimension is $3+s$ as claimed.

The obstruction concerns **redundant split rows**. It neither shows that every placement of auxiliary primes fails nor makes a large Selmer group an obstruction to a rational point. In particular the unconditional part of the proposition does not claim existence of an everywhere locally soluble member for arbitrary fixed $n$.
