# Fixed coefficients and a prime multiplier

This is a pointwise corollary of the [density argument](AlmostAll.md), with one additional quantifier made explicit. It does not remove the multiplier. Use the same recent low-corank input for the implication from $2$-Selmer dimension to a rational point.

**Claim.** Fix an admissible positive integer $R$. Fix also an arbitrary finite modulus $m$ and a reduced residue $b$ modulo $m$. Among the primes $p\equiv b\bmod m$, a relative natural density of one gives a soluble coefficient $Rp$. One may require this for any finite list of fixed admissible integers $R$ at the same time. Excluding $p\mid290R$ makes no difference.

If $R$ itself is in H3, every such $Rp$ outside a finite set remains in H3. Indeed a squarefree integer not represented by $x^2+3y^2$ has a prime divisor $q\equiv2\bmod3$ when it is odd. For completeness, an odd prime $q\equiv1\bmod3$ splits in the Euclidean ring of Eisenstein integers. A generator of norm $q$ can be multiplied by a unit to be 1 modulo 2 since the residue field is $\mathbb F_4$ and the units map onto its multiplicative group. Its coefficient on the primitive cube root of unity is then even, so its norm has shape $x^2+3y^2$. The factor 3 is represented too, and the form is multiplicative. Conversely a prime $q>2$ congruent to 2 modulo 3 dividing $x^2+3y^2$ must divide $x,y$, so cannot divide a squarefree represented number. For an arbitrary admissible $R$ one can always choose $p\equiv2\bmod3$ if the residue restrictions allow it, to ensure $Rp$ is outside the old family.

## Proof

An exceptional set of size $o(N)$ among integers alone would not imply the claim, so start again from the construction. Take $d=R$ throughout the [adaptive twist lemma](AdaptiveTwist.md). The fixed coefficient primes above 7 are all put into $d_s$ from the outset, and the column for 7 is present whether or not $7\mid R$. The admissible residues in (2) of [the main argument](AlmostAll.md) exist for each such prime. The conditions at 2, 3 and 7 are unchanged. No dependence on the varying prime is needed.

All uniform lower bounds and rank estimates in §§2–3 of the main argument apply for this fixed input. There is one important modification. In the short-divisor estimate (6) the argument there averages over $n$. Here $c$ ranges through the **fixed** set of divisors of $7d_s$. For each such $c$, with $u=cd'$ and $(c,d')=1$, one has
$$
 \frac{8^{\omega(d')}}{d'}\le c\frac{9^{\omega(u)}}{u}.
$$
Use the same random-row estimate on $u>1$ coprime to 6, including the case $d'=1,c>1$. The total constant $\sum_{c\mid7d_s}c$ is fixed, so Markov over the rows alone gives the requisite initial family. This step has no uniformity in $R$. No medium or large factors remain to be filtered.

With $Y$ the slope height and $L=\log\log Y$, §5 now gives $\lfloor e^{1000L}\rfloor$ slopes with disjoint supports outside $2,3,7$, each of size at most $s=460L+8$ with all primes larger than $(\log Y)^{10000}$. In particular all these supports are disjoint from $mR$ for sufficiently large $Y$.

Refine $p\equiv b\bmod m$ into reduced classes modulo $\operatorname{lcm}(m,168R)$ to fix all the signs at the coefficient primes and initial places. In each refined class the deterministic twist lemma supplies a successful bit assignment at each slope. For fixed $Y$, the prime number theorem in arithmetic progressions and CRT give independent uniform signs on these disjoint supports, up to omission of finitely many primes dividing a support. Thus the relative upper density of unsuccessful primes in the refined class is at most
$$
 \left(1-2^{-s}\right)^{\lfloor e^{1000L}\rfloor}\longrightarrow0.
$$
The prime-counting limit is taken first with $Y$ fixed. This proves the claim on every refined class, hence on the initial class. A finite union of zero-density exceptional sets has zero density. $\square$

## What this leaves open

Prescribing $p\equiv1\bmod m$ with $m$ divisible by 8 and all primes in any given finite set makes $p$ a square at those completions. The slopes proving solubility of $Rp$ can still involve new primes outside that set. The [replacement lemma](../selmer/replacement.md) does not authorize dropping $p$ here. Its hypotheses tie the individual symbols at a specific set of bad primes on a fixed curve. No conclusion about $R$ itself follows.
