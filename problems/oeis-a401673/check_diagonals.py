"""Count the top three diagonal coefficients on an even king-grid rectangle."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


def single_orientation(a, b, pairs):
    """Count 2*pairs horizontal dominoes, all other pieces diagonal."""
    stripe = [comb(a + k, 2 * k) for k in range(min(a, pairs) + 1)]
    counts = [1] + [0] * pairs
    for _ in range(b):
        counts = [
            sum(stripe[j] * counts[k - j] for j in range(min(k, len(stripe) - 1) + 1))
            for k in range(pairs + 1)
        ]
    return counts[pairs]


@cache
def delannoy(start, end):
    x, y = (v - u for u, v in zip(start, end))
    if min(x, y) < 0:
        return 0
    return sum(comb(x, j) * comb(y, j) * 2**j for j in range(min(x, y) + 1))


@cache
def two_paths(starts, ends):
    """Unordered matching of labelled starts to ends by disjoint monotone paths."""
    s, t = starts
    u, v = ends
    total = delannoy(s, u) * delannoy(t, v) + delannoy(s, v) * delannoy(t, u)
    if not total:
        return 0
    lo = [max(i, j) for i, j in zip(s, t)]
    hi = [min(i, j) for i, j in zip(u, v)]
    first = {}
    for z in product(range(lo[0], hi[0] + 1), range(lo[1], hi[1] + 1)):
        pairs = delannoy(s, z) * delannoy(t, z)
        pairs -= sum(count * delannoy(w, z)**2 for w, count in first.items())
        if pairs:
            first[z] = pairs
    return total - 2 * sum(k * delannoy(z, u) * delannoy(z, v) for z, k in first.items())


def mixed_from_paths(a, b):
    """Finite Delannoy sum for exactly two horizontal and two vertical pieces."""
    h, w = 2 * a, 2 * b
    horiz = [[((r, c), (r, c + 1)) for r in range(p, h, 2) for c in range(w - 1)]
             for p in (0, 1)]
    vert = [[((r, c), (r + 1, c)) for c in range(p, w, 2) for r in range(h - 1)]
            for p in (0, 1)]
    total = 0
    for edges in product(*horiz, *vert):
        holes = {cell for edge in edges for cell in edge}
        if len(holes) != 8:
            continue
        ends_by_color = [[[], []], [[], []]]
        for r, c in holes:
            color = (r + c) % 2
            # An unmatched odd-row cell starts a path to an unmatched even-row cell.
            # Coordinates increase in both permitted step directions.
            block = (-(r // 2), (1 if color else -1) * (c // 2))
            ends_by_color[color][1 - r % 2].append(block)
        count = 1
        for starts, ends in ends_by_color:
            if len(starts) != 2:
                count = 0
                break
            count *= two_paths(tuple(sorted(starts)), tuple(sorted(ends)))
            if not count:
                break
        total += count
    return total


def mixed_by_rows(a, b):
    """Independent matching transfer retaining the two straight-piece budgets."""
    width, height = 2 * min(a, b), 2 * max(a, b)
    full = (1 << width) - 1

    @cache
    def transitions(incoming, horizontal):
        outgoing_size = width - incoming.bit_count() - 2 * horizontal
        if outgoing_size < 0:
            return {}
        # A frontier is (current-row occupancy, next-row occupancy, vertical count).
        frontier = {(incoming, 0, 0): 1}
        for c in range(width):
            bit = 1 << c
            next_frontier = Counter()
            for (occupied, below, vertical), count in frontier.items():
                # Sites strictly left of c-1 can no longer receive an outgoing edge.
                sealed = (1 << max(0, c - 1)) - 1
                if (sealed & ~below).bit_count() > width - outgoing_size:
                    continue
                if below.bit_count() > outgoing_size:
                    continue
                if occupied & bit:
                    next_frontier[occupied, below, vertical] += count
                    continue
                if horizontal and c + 1 < width and not occupied & (bit << 1):
                    # Count internal dominoes implicitly from the output size.
                    next_frontier[occupied | bit | (bit << 1), below, vertical] += count
                for col in range(max(0, c - 1), min(width, c + 2)):
                    target = 1 << col
                    new_vertical = vertical + (col == c)
                    if new_vertical <= 2 and not below & target:
                        next_frontier[occupied | bit, below | target, new_vertical] += count
            frontier = next_frontier
        return {(below, vertical): count for (occupied, below, vertical), count in frontier.items()
                if occupied == full and below.bit_count() == outgoing_size}

    # One horizontal piece must lie in an even row, the other in an odd row.
    states = {(0, 0, 0): 1}
    for row in range(height):
        allowed = 1 << (row % 2)
        following = Counter()
        for (incoming, h_used, v_used), ways in states.items():
            for horizontal in range(1 if h_used & allowed else 2):
                out_size = width - incoming.bit_count() - 2 * horizontal
                if row % 2 == 0 and out_size < width - 2:
                    continue
                if row % 2 == 1 and out_size > 2:
                    continue
                for (below, vertical), count in transitions(incoming, horizontal).items():
                    if v_used + vertical <= 2 and (row + 1 < height or not below):
                        following[below, h_used | (allowed if horizontal else 0),
                                  v_used + vertical] += ways * count
        states = following
    return states.get((0, 3, 2), 0)


def direct(a, b):
    """Literal first-free-cell matching counts, capped at four ordinary pieces."""
    h, w = 2*a, 2*b
    neighbors = [[] for _ in range(h*w)]
    for r, c in product(range(h), range(w)):
        for dr, dc in ((0, 1), (1, -1), (1, 0), (1, 1)):
            if r+dr < h and 0 <= c+dc < w:
                neighbors[r*w+c].append(((r+dr)*w+c+dc, int(dr == 0), int(dc == 0)))

    @cache
    def count(free, horizontal, vertical):
        if not free:
            return int(horizontal == vertical == 0)
        first = (free & -free).bit_length() - 1
        remainder = free ^ (1 << first)
        return sum(count(remainder ^ (1 << j), horizontal - dh, vertical - dv)
                   for j, dh, dv in neighbors[first]
                   if remainder & (1 << j) and dh <= horizontal and dv <= vertical)

    return {(horiz, vert): count((1 << (h*w)) - 1, horiz, vert)
            for horiz, vert in ((0, 0), (2, 0), (0, 2), (4, 0), (0, 4), (2, 2))}


def square_four(n):
    return 2 * single_orientation(n, n, 2) + mixed_by_rows(n, n)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--square", type=int, nargs="+", default=[],
                        help="also count the four-straight coefficient for each listed n")
    args = parser.parse_args()
    for a, b in ((1, 1), (1, 2), (2, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)):
        result = direct(a, b)
        assert result[0, 0] == 1
        for d in (1, 2):
            assert result[2*d, 0] == single_orientation(a, b, d)
            assert result[0, 2*d] == single_orientation(b, a, d)
        assert result[2, 2] == mixed_from_paths(a, b) == mixed_by_rows(a, b)
        print(f"{2*a} x {2*b}: mixed = {result[2, 2]}; all three methods agree")
    published = (105, 6638, 363228, 17208514, 742106657, 30242610148,
                 1188567258096, 45563013169516, 1715396575724081)
    for n, expected in enumerate(published, start=2):
        assert square_four(n) == expected
    print("All nine published four-straight coefficients for n=2 through n=10 agree.")
    for n in args.square:
        if n < 2:
            parser.error("--square must be at least 2")
        print(f"n = {n}: T(n, n^2 - 2) = {square_four(n)}")


if __name__ == "__main__":
    main()
