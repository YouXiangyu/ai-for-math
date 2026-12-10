"""Two full finite Selmer certificates for the slope -33/20.
All verification is exact and uses only the standard library."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

OLD_PRIMES = [2, 3, 5, 7, 11, 13, 41, 53, 233, 401, 2347]
CORE = 233
TEMPLATE = 113
U = 429
V = -1060
H = 2009
K = 3609
G = 2347


def reduce_basis(vectors):
    pivots = {}
    for value in vectors:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return pivots


def ord_unit(value, p):
    length = 0
    while value % p == 0:
        value //= p
        length += 1
    return length, value


def local_dimension(p):
    return 1 if p == 0 else 3 if p == 2 else 2


def squareclass(value, p):
    assert value
    value = Fraction(value)
    if p == 0:
        return int(value < 0)
    v, a = ord_unit(value.numerator, p)
    w, b = ord_unit(value.denominator, p)
    if p == 2:
        unit = (a * pow(b, -1, 8)) % 8
        units = {1: 0, 7: 2, 5: 4, 3: 6}
        return (v-w) % 2 | units[unit]
    unit = (a * pow(b, -1, p)) % p
    return (v-w) % 2 | (int(pow(unit, (p-1)//2, p) == p-1) << 1)


def local_pair(c, d, p):
    return squareclass(c, p) | (squareclass(d, p) << local_dimension(p))


def point_image(x, a, b, p):
    if x == 'O':
        return 0
    if x == 0:
        return local_pair(a*b, a, p)
    if x == '-A':
        return local_pair(-a, a*(a-b), p)
    assert x not in (-a, -b)
    assert not squareclass(x*(x+a)*(x+b), p), (x,p)
    return local_pair(x, x+a, p)


def local_witnesses(n):
    both = [0, '-A']
    data = {0: [0], 2: [0, '-A', Fraction(5,4)], 3: both, 5: both,
            7: ['-A',1], 11: both, 13: [0,2], 41: ['-A',1],
            53: both, 233: both, 401: both, 2347: [0,2]}
    if n == CORE*TEMPLATE:
        data.update({3:[0,2], 5:[0,2], 41:['-A',31], 113:both})
    return data


def certificate(n):
    a, b = n*U*K, n*V*G
    assert a-b == n*H**2
    generators = [-1, *sorted(OLD_PRIMES + ([TEMPLATE] if n != CORE else []))]
    witness = local_witnesses(n)
    assert set(witness) == {0, *generators[1:]}
    rows = []
    for p, coordinates in witness.items():
        width = local_dimension(p)
        vectors = [point_image(x,a,b,p) for x in coordinates]
        assert len(reduce_basis(vectors)) == width
        assert len(reduce_basis(vectors+[local_pair(-U*V,n*U*H,p)])) == width
        columns = [squareclass(i,p) for i in generators]
        columns += [value << width for value in columns]
        for test in range(1, 1 << (2*width)):
            if any((value & test).bit_count() % 2 for value in vectors):
                continue
            rows.append(sum(1<<j for j,value in enumerate(columns)
                            if (value & test).bit_count() % 2))
    rank = len(reduce_basis(rows))
    dim = 2*len(generators) - rank
    print('coefficient',n,'global bits',2*len(generators),'rank',rank,'Selmer dimension',dim)
    assert dim == 3


def run():
    assert gcd(33,20) == 1
    assert U == (-33)*(-13) and V == 20*(-53)
    assert H == 7*7*41 and K == 9*401 and G == 2347
    for p in [*OLD_PRIMES,TEMPLATE]:
        assert all(p%d for d in range(2,isqrt(p)+1))
    assert TEMPLATE % 8 == 1 and TEMPLATE % 3 == 2
    assert [p for p in OLD_PRIMES if p != 2 and pow(TEMPLATE%p,(p-1)//2,p)==p-1] == [3,5]
    assert [squareclass(CORE*x,TEMPLATE) for x in [U*K,V*G,H*H]] == [2,2,0]
    certificate(CORE)
    certificate(CORE*TEMPLATE)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    run()
