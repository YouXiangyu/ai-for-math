"""Count residue classes using the Chinese remainder theorem, without density assumptions."""

from math import gcd, isqrt, lcm, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def old_class(n):
    return n % 24 in (1, 23) and n % 5 in (1, 4) and n % 13 in (1, 3, 4, 9, 10, 12)


def fibonacci_upto(limit):
    a, b = 1, 2
    while a <= limit:
        yield a
        a, b = b, a + b


def primes_upto(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            first = p * p
            flags[first::p] = b'\x00' * (1 + (limit - first) // p)
    return (p for p, flag in enumerate(flags) if flag)


def main():
    factors = [(3, 7), (5, 11), (89,), (233,), (13, 29), (3, 7, 47), (1597,)]
    fibonacci = set(fibonacci_upto(1597))
    prior = {2, 3, 5, 13}
    old_classes = sum(old_class(r) for r in range(1560))
    total, remaining = old_classes, old_classes
    modulus = 1560
    for row in factors:
        denominator = prod(row)
        assert denominator in fibonacci and all(prime(q) for q in row)
        new = set(row) - prior
        assert len(new) == 1 and len(row) == len(set(row))
        q = new.pop()
        assert gcd(modulus, q) == 1
        # For each previous class all signs except the Legendre symbol at q
        # are fixed. Exactly half the units modulo q give either required sign.
        signs = [pow(x, (q - 1) // 2, q) for x in range(1, q)]
        assert signs.count(1) == signs.count(q - 1) == (q - 1) // 2
        total *= q - 1
        remaining *= (q - 1) // 2
        modulus = lcm(modulus, q)
        prior.add(q)
    witnesses = {}
    for p in range(5, 3195):
        if prime(p) and old_class(p):
            witnesses[p] = next(f for f in fibonacci_upto((p - 1) // 2)
                                if pow(f, (p - 1) // 2, p) == p - 1)
    assert len(witnesses) == 21 and old_classes == 24 and total == 128 * remaining
    print('Old classes modulo 1560:', old_classes)
    print('Expanded modulus, old lifts, surviving classes:', modulus, total, remaining)
    print('Small prime and Fibonacci witness:', list(witnesses.items()))
    tested = in_old = 0
    survivors = {}
    for p in primes_upto(1_000_000):
        if p <= 3194:
            continue
        tested += 1
        if not old_class(p):
            continue
        in_old += 1
        if all(pow(prod(row), (p - 1) // 2, p) == 1 for row in factors):
            survivors[p] = next(f for f in fibonacci_upto((p - 1) // 2)
                                if pow(f, (p - 1) // 2, p) == p - 1)
    assert (tested, in_old, len(survivors)) == (78046, 4798, 23)
    print('Primes in (3194, 10^6], old candidates, seven-test survivors:',
          tested, in_old, len(survivors))
    print('Surviving primes with further witnesses:', sorted(survivors.items()))


if __name__ == '__main__':
    main()
