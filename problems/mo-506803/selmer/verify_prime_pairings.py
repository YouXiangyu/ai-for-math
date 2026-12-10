"""Finite old-place Selmer profiles and Cassels--Tate commutator ranks."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod

from selmer import basis, dim, fibre, local, orth, sqclass

ODD = (3, 5, 7, 17, 137, 193, 257, 467, 94849)
GENS = (-1, 2, *ODD)
WIDTH = len(GENS)
MASK = (1 << WIDTH) - 1


def number_bits(*factors):
    return sum(1 << GENS.index(q) for q in factors)


def old_rows(place, twist):
    a, b, _, _, _ = fibre(twist, -137, 120)
    group = local(a, b, place)
    width = dim(place)
    assert group is not None
    images = [item[2] for item in group]
    assert len(basis(images)) == width
    cols = [sqclass(q, place) for q in GENS]
    cols += [col << width for col in cols]
    return [sum(1 << j for j, col in enumerate(cols) if (col & form).bit_count() % 2)
            for form in orth(images, 2*width)]


def wedge(x, y):
    return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << bit
               for bit, (i, j) in enumerate(combinations(range(WIDTH), 2)))


def cup_polynomial(x, y):
    off_diagonal = wedge(x & MASK, y >> WIDTH) ^ wedge(x >> WIDTH, y & MASK)
    diagonal = ((x & MASK) & (y >> WIDTH)) ^ ((x >> WIDTH) & (y & MASK))
    return off_diagonal | (diagonal << (WIDTH*(WIDTH-1)//2))


def span_vectors(bas):
    values = [0]
    for x in bas:
        values += [v ^ x for v in values]
    return values


def nonsquare(p):
    return next(x for x in range(2, p) if pow(x, (p-1)//2, p) == p-1)


@lru_cache(maxsize=None)
def invertible_alternating_masks(size):
    pairs = list(combinations(range(size), 2))
    good = []
    for mask in range(1 << len(pairs)):
        rows = [0] * size
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if len(basis(rows)) == size:
            good.append(mask)
    return good


def coset_success_floor(space, target):
    n = len(space)
    if n % 2 == 0:
        return Fraction()
    ordered = [target]
    for value in space:
        if len(basis(ordered+[value])) > len(ordered):
            ordered.append(value)
    assert len(ordered) == n
    coeffs = [cup_polynomial(x, y) for x, y in combinations(ordered, 2)]
    columns = [sum(((v >> bit) & 1) << j for j, v in enumerate(coeffs))
               for bit in range(WIDTH*(WIDTH+1)//2)]
    low_pivots = {}
    for value in columns:
        while value:
            j = (value & -value).bit_length()-1
            if j not in low_pivots:
                low_pivots[j] = value
                break
            value ^= low_pivots[j]
    head = n-1
    assert all(j in low_pivots for j in range(head))
    tail = basis(value >> head for j, value in low_pivots.items() if j >= head)
    descending = sorted(tail.items(), reverse=True)
    counts = Counter()
    for mask in invertible_alternating_masks(head):
        for bit, value in descending:
            if (mask >> bit) & 1:
                mask ^= value
        counts[mask] += 1
    coset_count = 1 << (head*(head-1)//2 - len(tail))
    minimum = 0 if len(counts) < coset_count else min(counts.values())
    return Fraction(minimum, 2**(head+len(tail)))


def count():
    old = {(0, 1): old_rows(0, 1)}
    for n in (1, 3, 5, 7):
        old[2, n] = old_rows(2, n)
    for q in ODD:
        old[q, 0] = old_rows(q, 1)
        if q not in (467, 94849):
            old[q, 1] = old_rows(q, nonsquare(q))

    a = number_bits(-1, 467)
    b = number_bits(94849)
    first, second = a, b | (b << WIDTH)
    target = first ^ second
    aggregates = defaultdict(lambda: [0, Fraction(), Fraction()])
    table = Counter()
    for unit in (1, 3, 5, 7):
        for free in product((0, 1), repeat=len(ODD)-2):
            signs = dict(zip(ODD, (*free, 0, 0)))
            constraints = old[0, 1] + old[2, unit]
            for q in ODD:
                constraints += old[q, signs[q]]
            odd = int(unit % 4 == 3)
            primebits = [odd, int(unit in (3, 5))]
            primebits += [signs[q] ^ (odd * ((q-1)//2 % 2)) for q in ODD]
            row = sum(x << j for j, x in enumerate(primebits))
            constraints += [row, row << WIDTH]
            space = list(orth(constraints, 2*WIDTH))
            span = set(span_vectors(space))
            n = len(space)
            assert first in span and second in span and n >= 2
            comm_rank = len(basis(cup_polynomial(x, y) for x, y in combinations(space, 2)))
            target_rank = len(basis(cup_polynomial(target, x) for x in space))
            full = comm_rank == n*(n-1)//2
            lower_success = Fraction()
            if full and n % 2 == 1:
                lower_success = Fraction(1, 2**(n-1)) * prod(
                    1-Fraction(1, 2**(2*j-1)) for j in range(1, (n-1)//2+1))
            refined = coset_success_floor(space, target)
            assert refined >= lower_success
            lower_success = refined
            lower_failure = 1-Fraction(1, 2**target_rank)
            band = aggregates[signs[3]]
            band[0] += 1
            band[1] += lower_success
            band[2] += lower_failure
            table[n, full, target_rank, lower_success] += 1
            if unit == 83 % 8 and all(signs[q] == int(pow(83, (q-1)//2, q) != 1)
                                        for q in ODD):
                c = number_bits(3, 5, 17, 467)
                d = number_bits(17)
                third = c | (d << WIDTH)
                assert 119085 == 3*5*17*467
                assert n == 3 and set(span_vectors((first, second, third))) == span
                assert comm_rank == 3 and target_rank == 2
    assert sum(v[0] for v in aggregates.values()) == 512
    for (n, full, r, success), v in sorted(table.items()):
        print("pure dimension", n, "all forms", full, "target rank", r, "success floor", success, "profiles", v)
    for label, band in sorted(aggregates.items()):
        print("prime mod 3", 1 if label == 0 else 2, "profiles", band[0],
              "absolute lower success", band[1]/2048, "absolute lower failure", band[2]/2048)
    return aggregates


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    count()
