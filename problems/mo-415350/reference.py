"""Independent reference using SymPy's general factorization and integer nth root."""
import argparse

from sympy import divisors, integer_nthroot

MODULUS = 7 * 9 * 13 * 19 * 31


def reference(first, last):
    residues = {pow(i, 3, MODULUS) for i in range(MODULUS)}
    candidates = survivors = solutions = 0
    for k in range(first, last + 1):
        for d in divisors(k**3 + 1):
            candidates += 1
            x = k + d
            quotient, remainder = divmod(x**3 + 1, d)
            assert remainder == 0
            survivors += quotient % MODULUS in residues
            y, exact = integer_nthroot(quotient, 3)
            if exact:
                assert x**3 + 1 == (x - k) * y**3
                solutions += 1
                print(f"solution k={k} d={d} x={x} y={y}")
    print(f"first_k={first} last_k={last} k_count={last-first+1} "
          f"divisors={candidates} cube_residue_survivors={survivors} solutions={solutions}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    args = parser.parse_args()
    if args.first < 1 or args.last < args.first:
        parser.error("require 1 <= first <= last")
    reference(args.first, args.last)
