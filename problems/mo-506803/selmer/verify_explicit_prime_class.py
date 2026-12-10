"""Rational Kummer anchors and explicit governing signs for the prime-83 profile."""
from fractions import Fraction
from math import gcd, isqrt, prod

U, V, H, G, K = 2329, -30840, 193**2, 3**4*467, 94849
A, B = U*K, V*G
OLD = (2, 3, 5, 17, 137, 193, 257, 467, 94849)
F1 = (-467, 1)
F2 = (94849, 94849)
F3 = (119085, 17)

# Pair, rational conic parameters, and (prime, square root of radicand, symbol).
ANCHORS = {
    "12": (-17954950, -3646753,
           ((13, 1, 1), (1783, 862, -1), (226649, 48286, 1),
            (11255665617337, 2105733578302, 1))),
    "13": (-2742860, 147439,
           ((173357, 7666, -1), (237620074999, 37918136907, -1))),
    "23": (-23011234, -12415,
           ((60689, 5028, 1), (955391, 245260, -1),
            (18064701995597, 7058842216243, -1))),
}
GOVERNING = {
    "12": (-467, 94849, 5327, 71, 18),
    "13": (-467, 17, 71, 1, 18),
    "23": (94849, 7005, 737, 1, 8),
}


def is_prime(p):
    return p > 2 and p % 2 == 1 and all(p % d for d in range(3, isqrt(p)+1, 2))


def symbol(q, p):
    r = pow(q % p, (p-1)//2, p)
    assert r in (1, p-1)
    return 1 if r == 1 else -1


def profile(n):
    return (n % 8, *(symbol(n, q) for q in OLD[1:]))


def artin(index, p, r):
    a, b, m, t, z = GOVERNING[index]
    assert m*m-a*t*t == b*z*z
    assert (r*r-a) % p == 0 and symbol(b, p) == 1
    value = symbol(m+t*r, p)
    assert value == symbol(m-t*r, p)
    return value


def check_anchor(index, s, t, rows):
    first = index != "23"
    M, L0, Y0, T0 = ((30840, 720641, 599, 49) if first
                       else (-30840*467, 5113, 1, 71))
    L = L0*(s*s-M*t*t) - 2*M*Y0*s*t
    Y = Y0*(s*s-M*t*t) + 2*L0*s*t
    T = T0*(s*s+M*t*t)
    target = F1 if first else F2
    n = prod(p for p, _, _ in rows)
    assert len({p for p, _, _ in rows}) == len(rows)
    assert gcd(n, prod(OLD)*7*29) == 1 and profile(n) == profile(83)
    for p, r, expected in rows:
        assert is_prime(p) and artin(index, p, r) == expected
        other = F2 if index == "12" else F3
        assert all(symbol(q, p) == 1 for q in (*target, *other))
    w = Y*Y + G*T*T if first else K*Y*Y - 81*T*T
    h = isqrt(w//n)
    assert h*h*n == w
    hscale = Fraction(h, 9*H)
    r, u, v = Fraction(L, H)/hscale, Fraction(Y, 9)/hscale, Fraction(T)/hscale
    f, g = target
    X = f*r*r
    third = f*g if first else 1
    assert X+n*A == g*u*u
    assert X+n*B == third*v*v
    assert X*(X+n*A)*(X+n*B) != 0
    return prod(e for _, _, e in rows)


def main():
    assert A-B == H*H
    anchors = {i:check_anchor(i, *data) for i, data in ANCHORS.items()}
    assert anchors == {"12": -1, "13": 1, "23": 1}
    for p, ra, rb, wanted in ((83, 23, 35, (1,1,1)),
                               (3467, 728, 764, (1,-1,-1)),
                               (6323, 573, 2, (1,-1,-1)),
                               (28307, 13120, 12796, (1,-1,-1))):
        assert is_prime(p) and profile(p) == profile(83)
        signs = tuple(anchors[i]*artin(i, p, rb if i == "23" else ra) for i in ANCHORS)
        assert signs == wanted
    print("Three rational Kummer anchors, nine auxiliary prime factors, all old local "
          "profiles, and all three governed Cassels--Tate signs at 83, 3467, 6323 and 28307 pass.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
