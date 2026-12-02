# Distinct greatest prime factors in the subtraction orbit

For an integer `x > 1`, subtract its greatest prime factor and continue until zero. Write `a(n)` for the number of distinct primes subtracted along the orbit from `n`. Two results here have different hypotheses. The finite example is unconditional. The general implication assumes Dickson’s prime-tuples conjecture. [OEIS A356428](https://oeis.org/A356428) · [Official submission](https://github.com/lefttosolve2/open-math-agents/pull/175874)

## An orbit with 22 different primes

\[
a(84297291090297519315242596)=22.
\]

The certificate follows 77 individual subtractions to the first state of the last phase. At that state the greatest prime is 11,249,565,573,121 and its cofactor is 7,493,381,903,701. Whenever a state is `p*c` with `p` prime and `1 ≤ c ≤ p`, its greatest prime is `p`. The remaining `c` steps therefore all subtract `p` and reach zero. This certifies the complete orbit without expanding the final trillions of steps.

For each of the 77 earlier states and the last state, the certificate exhibits its value as `p` times a product of positive integers at most `p`. This proves that `p` is the largest prime factor once its primality has been verified. The certificate includes 67 recursive Lucas primality checks. Starting the orbit at the first state of any of its 22 phases also gives examples for all counts from 1 through 22. The public A356429 entry lists least starting values through count 15. The witness above gives an upper bound for the least starting value for count 22. [OEIS A356429](https://oeis.org/A356429)

## Why Dickson’s conjecture implies unboundedness

Fix `K ≥ 1` and put `C_j = K + 1 - j` for `0 ≤ j ≤ K`. Choose strictly increasing positive integer coefficients `a_0, …, a_(K+1)` satisfying

\[
C_j a_j=C_{j+1}a_{j+2}\qquad(0\leq j<K).
\]

For example, begin with rational coefficients `a_0 = K+1`, `a_1 = K+2`, use the displayed recurrence, and clear the finitely many denominators. For the first nontrivial comparison, `(K+1)² > K(K+2)` implies `a_1 < a_2`. For the induction, let `c = C_(j+2) > 0`. The two recurrences give `c(c+1)a_(j+2) = c(c+2)a_j` and `c(c+1)a_(j+3) = (c+1)²a_(j+1)`. Since `(c+1)² > c(c+2)`, each inequality `a_j < a_(j+1)` propagates two indices. Lean constructs integer coefficients directly using powers of `K!`.

Apply Dickson’s conjecture to the linear forms `1+a_i*t` for `1 ≤ i ≤ K+1`. They have positive leading coefficients, are primitive and irreducible over the integers, and have no fixed prime divisor in their product since all take the value 1 at `t=0`. Dickson’s conjecture thus gives `t ≥ K+1` for which all these forms are prime. [Dickson’s original paper](https://oeis.org/wiki/File%3AA_new_extension_of_Dirichlet%27s_theorem_on_prime_numbers.pdf)

Set `p_j = 1 + a_j*t` and `x_j = C_j*p_j*p_(j+1)`. The prime `p_(j+1)` is at least both other factors. Since `C_j = C_(j+1)+1`, the coefficient identity gives `C_j*p_j = C_(j+1)*p_(j+2)+1`. Consequently `x_j-p_(j+1) = x_(j+1)`. The orbit from `x_0` therefore encounters the `K+1` distinct primes `p_1, …, p_(K+1)`. The primality assumption is the remaining obstacle to unconditional unboundedness.

## Reproduction

The independent verifier uses Python’s standard library. The certificate generator uses SymPy to factor the states and find Lucas witnesses. The verifier checks the integer products and modular exponentiations itself.

```sh
python verify_certificate.py record22.json
python make_certificate.py 84297291090297519315242596 regenerated.json
python verify_certificate.py regenerated.json
```

The search used two independent integer multipliers for the even- and odd-indexed coefficient sequences. The recurrence only connects indices of the same parity. The search retained interleaving prime tuples and extended each resulting trajectory backwards through admissible smooth cofactors. To regenerate the search, place `search.py`, `reverse.py` and `hybrid.py` in the same directory and run the following command.

```sh
python hybrid.py 12 60000000 210 --beam 100 --cap 120 --pairs 25000 --out search-result.json
```

`A356428.lean` is the standalone Lean verification of the exact orbit count and the conditional implication. It uses Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The official files use the additional site modules. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

The SHA-256 of `record22.json` is `dd3cbe7d88f9b325dcf14945fe3da7c7a1456c97540b9f8048bf43653d6c5272`.
