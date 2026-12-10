"""Exact arithmetic behind the fixed-fibre Hasse failure at n=26647."""
from fractions import Fraction
from math import isqrt

SUPPORT = (2, 3, 5, 7, 17, 29, 137, 193, 257, 467, 94849)
ROWS = ((83047, 29688, 36133, 37000, 1), (26647, 11718, 555, 11248, -1))


def is_prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def symbol(value, p):
    residue = pow(value, (p-1)//2, p)
    assert residue in (1, p-1)
    return 1 if residue == 1 else -1


def main():
    assert 5327**2 + 467*71**2 == 18**2 * 94849
    assert all(is_prime(p) for p in SUPPORT)
    U, V, H, G, K = 2329, -30840, 193**2, 3**4*467, 94849
    assert U*K - V*G == H**2
    u, v, z, D = 2, 19, Fraction(847, 193), Fraction(13, 386)
    assert V*u**2 + U*v**2 == H*z**2
    assert H*u**2 + G*z**2 == 4*83047*U*D**2
    assert H*v**2 == K*z**2 - 4*83047*V*D**2
    assert 26647 == 130**2 + 3*57**2
    assert 187**4 + 73**4 + 114**4 == 2*26647**2
    profile = (1, -1, -1, 1, 1, 1, -1, 1, 1, 1)
    for p, r, s, theta, artin in ROWS:
        assert is_prime(p) and p not in SUPPORT and p % 8 == 7
        assert tuple(symbol(p, ell) for ell in SUPPORT if ell != 2) == profile
        assert (r*r + 467) % p == 0
        assert (s*s - 94849) % p == 0
        assert (5327 + 71*r) % p == theta
        assert symbol(theta, p) == symbol(5327 - 71*r, p) == artin
    print("Both complete local profiles, the rational point at 83047, and opposite "
          "central Artin signs at 83047 and 26647 are verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
