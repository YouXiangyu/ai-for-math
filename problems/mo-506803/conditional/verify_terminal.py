"""Recheck eight actual simultaneous-prime specializations.

Run with python -B verify_terminal.py. Requires SymPy for factor discovery.
All claimed primes are certified recursively by the full factorization
of p-1 and modular order witnesses. The search over progressions is not rerun.
"""
from functools import cache
from math import gcd, prod

from sympy import factorint

from symbolic_selmer import prime_plan
import selmer  # module in ../selmer imported by symbolic_selmer


# (n, zero-based index in the final progression, optional slope residues).
# For 41 the first admissible slope 9 had no hit at indices 0..24,999,999.
# The other admissible slope 32 produced the successful row.
EXAMPLES = [
    (3, 2189472, None),
    (11, 1, None),
    (33, 642745, None),
    (41, 8134429, {41: 32}),
    (77, 383842, None),
    (1019, 37628, None),
    (1157, 1467288, None),
    (1193, 9126475, None),
]


@cache
def certify_prime(p):
    if p == 2:
        return
    if p <= 2 or p % 2 == 0:
        raise ArithmeticError(("invalid prime", p))
    powers = {int(q): int(e) for q, e in factorint(p-1).items()}
    if any(q <= 1 or e <= 0 for q, e in powers.items()):
        raise ArithmeticError(("bad factor", p))
    if prod(q**e for q, e in powers.items()) != p-1:
        raise ArithmeticError(("incomplete factorization", p))
    for q in powers:
        certify_prime(q)
        for a in range(2, min(p, 500)):
            if pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1:
                break
        else:
            raise ArithmeticError(("no modular witness", p, q))


def verify(n, index, ks):
    plan = prime_plan(n, ks)
    a, b = plan["a"] + index * plan["step"], plan["b"]
    la, lp, lm = (plan["divisors"][k] for k in "a+-")
    e = plan["e"]
    values = (a, a+b, a-b, a*a-2*a*b-b*b, (a-b)**2+2*b*b, 3*a*a+2*a*b+b*b)
    divisors = (la, lp, lm, 1, 1, 3**e)
    if any(x % d for x, d in zip(values, divisors)):
        raise ArithmeticError("nonintegral polynomial value")
    large = {x//d for x, d in zip(values, divisors)}
    fixed = {2, 3, *selmer.factors(b), *selmer.factors(n),
             *(p for _, p in plan["controls"])}
    if len(large) != 6 or large & fixed:
        raise ArithmeticError("large prime labels collided")
    support = fixed | large
    for p in support:
        certify_prime(p)

    def known_factors(x):
        y = abs(x)
        if y == 0:
            raise ArithmeticError("zero input for factorization")
        ans = []
        for p in sorted(support):
            if y % p == 0:
                ans.append(p)
                while y % p == 0:
                    y //= p
        if y != 1:
            raise ArithmeticError(("unaccounted factor", x, y))
        return tuple(ans)

    # Replace only trial division. All local Kummer computations, target
    # membership tests and global matrix ranks come from the independent code.
    original = selmer.factors
    try:
        selmer.factors = known_factors
        dimension, _ = selmer.analyse(n, a, b, early=False)
    finally:
        selmer.factors = original
    if dimension != 3 or plan["expected"] != 3:
        raise ArithmeticError((n, dimension, plan))
    print(f"n={n}, a={a}, b={b}, initial={plan['initial']}, "
          f"controls={len(plan['controls'])}, actual={dimension}")


if __name__ == "__main__":
    for example in EXAMPLES:
        verify(*example)
