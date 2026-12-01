"""Finite verification for erdos-366. See the accompanying README."""

from bisect import bisect_right
from math import gcd, isqrt


def root_floor(n, power):
    """Integer floor of a positive-degree root, using exact arithmetic."""
    lo, hi = 0, 1
    while hi**power <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**power <= n:
            lo = mid
        else:
            hi = mid
    return lo


def cube_full_by_factoring(n):
    divisor = 2
    while divisor * divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if 0 < exponent < 3:
            return False
        divisor += 1
    return n == 1


def check_cube_full():
    limit = 10**15 + 1
    squarefree = [
        x for x in range(1, root_floor(limit, 4) + 1)
        if all(x % (d * d) for d in range(2, isqrt(x) + 1))
    ]
    values = []
    # Sort each prime exponent by its residue mod 3:
    # e = 3k, 3k+4 or 3k+5. Thus n = a^3 b^4 c^5 uniquely, with
    # squarefree, coprime b and c. The variable a need not be coprime to them.
    for c in squarefree:
        if c**5 > limit:
            break
        for b in squarefree:
            weight = b**4 * c**5
            if weight > limit:
                break
            if gcd(b, c) == 1:
                values.extend(a**3 * weight for a in range(1, root_floor(limit // weight, 3) + 1))
    values.sort()
    small = [n for n in range(1, 100_002) if cube_full_by_factoring(n)]
    assert small == values[:bisect_right(values, 100_001)]
    gap, left, right = min((b - a, a, b) for a, b in zip(values, values[1:]))
    assert gap > 1
    print(f'Cube-full counts: {len(small)} through 100001; {len(values)} through {limit}')
    print(f'Smallest gap: {gap}, between {left} and {right}')


if __name__ == "__main__":
    check_cube_full()
