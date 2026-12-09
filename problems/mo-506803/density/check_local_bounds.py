"""Small exact checks for the rank sieve and the fixed-P mean; not an asymptotic proof."""

from math import isqrt


def primes(limit):
    for p in range(3, limit + 1, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def symbol(u, p):
    b = pow(u % p, (p - 1) // 2, p)
    return -1 if b == p - 1 else b


def forms(a, b):
    return (a, b, a + b, a - b, a*a - 2*a*b - b*b,
            (a - b)**2 + 2*b*b, (a + b)**2 + 2*a*a)


def check_roots():
    count = 0
    for p in primes(991):
        if p == 3:
            continue
        roots = [set() for _ in range(7)]
        for k in range(p + 1):
            a, b = (k, 1) if k < p else (1, 0)
            u, v, plus, minus, h, kform, g = forms(a, b)
            assert g + h == 4*a*a and kform - h == 4*b*b
            for i, value in enumerate((u, v, plus, minus, h, kform, g)):
                if value % p == 0:
                    roots[i].add(k)
        sizes = [1, 1, 1, 1, 1 + symbol(2, p),
                 1 + symbol(-2, p), 1 + symbol(-2, p)]
        assert list(map(len, roots)) == sizes
        assert len(set().union(*roots)) == sum(sizes)
        if p % 24 in (1, 23, 13, 17):
            bits = tuple(int(symbol(k, p) == -1) for k in (-1, 2, 3))
            assert bits == {1: (0, 0, 0), 23: (1, 0, 0),
                            13: (0, 1, 0), 17: (0, 0, 1)}[p % 24]
        count += 1
    return count


def check_fixed_p():
    count = 0
    for p in primes(43):
        for e in range(1, 4):
            modulus = p**e
            for P in (1, p, p**2, p**3):
                square_roots = 0
                product_roots = 0
                for mu in range(modulus):
                    twice_h = (mu + P)**2 - 2*P*P
                    square_roots += (twice_h % modulus == 0)
                    product_roots += (mu * twice_h % modulus == 0)
                assert square_roots <= 2*p**(e // 2)
                assert product_roots**3 <= 27*p**(2*e)
                if P % p:
                    assert product_roots == 2 + symbol(2, p)
                count += 1
    return count


def check_majorant():
    count = 0
    for chi in (-1, 1):
        for i in range(21):
            for j in range(21):
                for small_hit in (0, 1):
                    e = i + j + 2*small_hit
                    f = 1 if e == 0 else 1 + chi if e == 1 else 2*(e + 1)**2
                    ri = sum(chi**a for a in range(i+1))
                    rj = sum(chi**a for a in range(j+1))
                    assert f >= ri*rj*2**small_hit
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks")
    print("projective root and row-symbol primes", check_roots())
    print("fixed-P prime-power counts", check_fixed_p())
    print("nonprimitive local majorant cases", check_majorant())
