"""Finite kernel census for OEIS A006415, with exact rational orbit weights."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def pairings(remaining):
    """Enumerate each fixed-point-free involution once, as pairs of darts."""
    if not remaining:
        yield ()
        return
    first = remaining[0]
    for i in range(1, len(remaining)):
        for tail in pairings(remaining[1:i] + remaining[i + 1:]):
            yield ((first, remaining[i]),) + tail


def connected(rotation, partner):
    seen = {0}
    pending = [0]
    while pending:
        dart = pending.pop()
        for adj in (rotation[dart], partner[dart]):
            if adj not in seen:
                seen.add(adj)
                pending.append(adj)
    return len(seen) == len(rotation)


def cycles(perm):
    seen = set()
    count = 0
    for start in range(len(perm)):
        if start in seen:
            continue
        count += 1
        current = start
        while current not in seen:
            seen.add(current)
            current = perm[current]
    return count


def tree_count(edges, vertices):
    count = 0
    for chosen in combinations(edges, vertices - 1):
        seen = {0}
        for _ in range(vertices - 1):
            for a, b in chosen:
                if a in seen or b in seen:
                    seen.update((a, b))
        count += len(seen) == vertices
    return count


def kernel_census(degrees):
    n_darts = sum(degrees)
    rotation = list(range(n_darts))
    vertex = [0] * n_darts
    splits = []
    start = 0
    for v, degree in enumerate(degrees):
        darts = list(range(start, start + degree))
        for i, d in enumerate(darts):
            rotation[d] = darts[(i + 1) % degree]
            vertex[d] = v
        splits.extend(combinations(darts, 2))
        start += degree

    # A split into two cyclic intervals swaps the successors at their two ends.
    split_rotations = []
    for a, b in splits:
        split = rotation.copy()
        split[a], split[b] = split[b], split[a]
        split_rotations.append(split)

    tested = surviving = trees = 0
    for pairs in pairings(tuple(range(n_darts))):
        tested += 1
        partner = [0] * n_darts
        for a, b in pairs:
            partner[a], partner[b] = b, a
        if not connected(rotation, partner):
            continue
        if cycles([rotation[partner[d]] for d in range(n_darts)]) != 2:
            continue
        if any(not connected(split, partner) for split in split_rotations):
            continue
        surviving += 1
        trees += tree_count([(vertex[a], vertex[b]) for a, b in pairs], len(degrees))
    centralizer = prod(d**m * factorial(m) for d, m in Counter(degrees).items())
    return tested, surviving, trees, centralizer


def irvine(n):
    terms = (4, 84, 456, 996, 950, 330)
    return sum(a * comb(n + 4, 4 + i) for i, a in enumerate(terms))


def degree_patterns(total, vertices, minimum=2):
    """All sorted degree multisets with the specified sum and vertex count."""
    if vertices == 0:
        if total == 0:
            yield ()
        return
    for first in range(minimum, total // vertices + 1):
        for rest in degree_patterns(total - first, vertices - 1, first):
            yield (first,) + rest


def direct_rooted_count(n):
    """Enumerate the original maps, including degree-two vertices, without subdivision."""
    darts = 2 * (n + 3)
    total = Fraction()
    for degrees in degree_patterns(darts, n + 1):
        _, _, trees, group = kernel_census(degrees)
        total += Fraction(darts * trees, group)
    assert total.denominator == 1
    return total.numerator


def main():
    weights = Counter()
    print('degrees, pairings, valid pairings, total spanning trees, centralizer')
    for degrees in ((6,), (3, 5), (4, 4), (3, 3, 4), (3, 3, 3, 3)):
        tested, valid, trees, group = kernel_census(degrees)
        print(degrees, tested, valid, trees, group)
        weights[len(degrees)] += Fraction(trees, group)

    def count(n):
        return 2 * (n + 3) * sum(w * comb(n + 5, v + 4) for v, w in weights.items())

    # Both sides are polynomials of degree <= 9 over Q. These ten points
    # certify identity for every n, including the small zero-binomial cases.
    assert [count(n) for n in range(10)] == [irvine(n) for n in range(10)]
    direct = [direct_rooted_count(n) for n in range(4)]
    assert direct == [count(n) for n in range(4)] == [4, 104, 1020, 6092]
    print('Direct counts before suppressing degree-two vertices:', direct)
    print('Orbit weights:', sorted(weights.items()))
    print('First eleven terms:', [int(count(n)) for n in range(11)])


if __name__ == '__main__':
    main()
