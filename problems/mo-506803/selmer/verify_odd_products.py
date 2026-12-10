"""Check the three prime Hasse failures, the soluble product, and cyclic examples."""
from math import prod

from verify_explicit_prime_class import artin, is_prime, profile, symbol

from selmer import analyse, basis

PRIMES = (
    (14867, 120, 6520, (1, -1, 1)),
    (66587, 18899, 27752, (1, 1, 1)),
    (1122467, 232342, 545525, (-1, 1, -1)),
)


def main():
    signs = []
    pset = [p for p, _, _, _ in PRIMES]
    rows = []
    for i, (p, a, b, expected) in enumerate(PRIMES):
        assert is_prime(p) and profile(p) == profile(83)
        e = tuple(artin(q, p, b if q == "23" else a) for q in ("12","13","23"))
        assert e == expected
        assert e[0] == 1 or e[1] != e[2]
        signs.append(e)
        row = sum((1 << j) for j, other in enumerate(pset)
                  if j != i and symbol(other, p) < 0)
        assert row.bit_count() == 1
        rows.append(row | (1 << i))
        assert analyse(p, -137, 120, False)[0] == 5
    assert len(basis(rows)) == 2
    assert all(prod(e[j] for e in signs) == -1 for j in range(3))
    n = prod(pset)
    assert n == 1111185004487843
    dim, certificate = analyse(n, -137, 120, False)
    assert dim == 5 and 2*len(certificate["gens"]) == 26 and len(certificate["local"]) == 13
    for r in range(1, 32, 2):
        m = r//2
        rows = [(int(m % 2) << i) | sum(1 << ((i+j) % r) for j in range(1,m+1))
                for i in range(r)]
        assert len(basis(rows)) == r-1
    print("Each of the three primes fails the target pairing, their product passes, "
          "and its independently computed full 2-Selmer dimension is 5.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
