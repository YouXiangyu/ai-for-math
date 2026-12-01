"""Enumerate every positive square centre up to 10^8 using exact arithmetic."""

from itertools import combinations
from math import isqrt


def opposite_offsets(root):
    centre = root**2
    offsets = set()
    for low in range(1, root):
        high_squared = 2 * centre - low**2
        if isqrt(high_squared)**2 == high_squared:
            offsets.add(centre - low**2)
    return offsets


def main():
    candidates = combinations_checked = solutions = 0
    first = None
    for root in range(1, 10_001):
        offsets = opposite_offsets(root)
        if len(offsets) < 4:
            continue
        candidates += 1
        if first is None:
            first = (root, sorted(offsets))
        for p, q in combinations(sorted(offsets), 2):
            if q == 2 * p:
                continue  # q-p would duplicate p.
            combinations_checked += 1
            if q - p in offsets and p + q in offsets:
                solutions += 1
    print('First centre root and its offsets:', first)
    print('Centres with four or more opposite pairs:', candidates)
    print('Pairs of corner offsets tested:', combinations_checked)
    print('Solutions:', solutions)
    assert first == (65, [2016, 3000, 3696, 4056])
    assert (candidates, combinations_checked, solutions) == (1491, 16881, 0)


if __name__ == '__main__':
    main()
