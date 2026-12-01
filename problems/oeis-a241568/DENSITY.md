# A density-one case of Sun's Fibonacci nonresidue conjecture

Let $E$ be the set of primes $p>3$ for which no positive Fibonacci number $F_r<p/2$ is a quadratic nonresidue modulo $p$. Then

$$\lim_{x\to\infty}\frac{\#\{p\le x:p\in E\}}{\pi(x)}=0.$$

Thus Sun's proposed witness exists for a set of primes of relative natural density one. The pointwise problem, including the possibility of infinitely many exceptional primes of density zero, remains open. This note gives an independent derivation and makes no claim of priority. [Sun's original paper](https://arxiv.org/abs/1405.0290) · [OEIS A241568](https://oeis.org/A241568)

**An unlimited supply of independent tests.** Fix any positive integer $s$. Choose distinct primes $r_1,\ldots,r_s$ congruent to 5 modulo 12. Such primes exist by the theorem on primes in arithmetic progressions. Write $m_i=F_{r_i}$. The Fibonacci recurrence modulo 8 returns to the initial pair $0,1$ after 12 steps because $F_{12}=144$ and $F_{13}=233$. Thus $m_i\equiv F_5\equiv5\pmod8$. Each $m_i$ is odd, congruent to 1 modulo 4, and nonsquare. Moreover $\gcd(F_a,F_b)=F_{\gcd(a,b)}$ implies $\gcd(m_i,m_j)=1$ for $i\ne j$. These Fibonacci congruence, nonsquareness and coprimality properties are independently checked in Lean. [Lean ingredients](DensityIngredients.lean) · [Mathlib strong divisibility identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Fib/Basic.lean)

**Counting signs.** For any odd nonsquare $m_i$, the Jacobi symbol $u\mapsto(\frac{u}{m_i})$ is a nontrivial character on the units modulo $m_i$. Indeed, choose a prime factor appearing to odd multiplicity, prescribe a quadratic nonresidue at that prime, and prescribe 1 at the other prime powers. The Chinese remainder theorem produces a unit of sign $-1$. Multiplying by this unit exchanges the two signs, so exactly half the units have sign $+1$. Put $M=\prod_i m_i$. Since the $m_i$ are pairwise coprime, precisely $\varphi(M)/2^s$ reduced classes modulo $M$ have all signs $+1$.

**Passing from classes to primes.** For any prime $p>2\max_i m_i$, all $m_i$ are nonzero modulo $p$ and lie below $p/2$. By quadratic reciprocity, since $m_i\equiv1\pmod4$, we have $(\frac{m_i}{p})=(\frac{p}{m_i})$. A prime in $E$ must therefore lie in one of those all-positive classes. For fixed $s$ and fixed $M$, the prime number theorem in arithmetic progressions gives relative natural density $1/\varphi(M)$ for each reduced class. The finitely many small primes do not affect the limit. Consequently the upper relative density of $E$ is at most $2^{-s}$. Taking the infimum over $s$ proves the assertion. No estimate uniform in growing moduli is used. [Prime number theorem in arithmetic progressions, Theorem 1.2](https://pub.math.leidenuniv.nl/~evertsejh/ant14-1.pdf)

The same proof permits any prescribed real threshold $B(p)\to\infty$: for a density-one set of primes, some positive Fibonacci nonresidue is smaller than both $p/2$ and $B(p)$. For each fixed finite collection of tests the two upper bounds eventually exceed all its members. The density limit is taken before increasing the number of tests. The analytic passage to density is a written proof; the companion Lean file checks the arithmetic ingredients only.

[返回题目](README.md)
