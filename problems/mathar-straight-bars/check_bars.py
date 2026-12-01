"""Check bars.md by tiling cells, applying board symmetries, and exact algebra."""

from collections import Counter

import sympy as sp


z = sp.Symbol("z")


def board_symmetries(height, width):
    """Return each distinct rectangle isometry as a permutation of cell IDs."""
    maps = set()
    for swap_axes in ([False, True] if height == width else [False]):
        for flip_y in (False, True):
            for flip_x in (False, True):
                permutation = []
                for y in range(height):
                    for x in range(width):
                        yy, xx = (x, y) if swap_axes else (y, x)
                        if flip_y:
                            yy = height - 1 - yy
                        if flip_x:
                            xx = width - 1 - xx
                        permutation.append(yy * width + xx)
                maps.add(tuple(permutation))
    return maps


def enumerate_board(height, width):
    """Cover the first empty cell and try every legal horizontal or vertical bar."""
    owners = [-1] * (height * width)
    placed = []
    symmetries = board_symmetries(height, width)
    oriented = Counter()
    orbits = Counter()
    seen = set()

    def record():
        count = 0
        for y in range(1, height):
            for x in range(1, width):
                i = y * width + x
                if len({owners[i], owners[i - 1],
                        owners[i - width], owners[i - width - 1]}) == 4:
                    count += 1
        oriented[count] += 1
        key = min(
            tuple(sorted(tuple(sorted(perm[i] for i in tile)) for tile in placed))
            for perm in symmetries
        )
        if key not in seen:
            seen.add(key)
            orbits[count] += 1

    def fill():
        if -1 not in owners:
            record()
            return
        i = owners.index(-1)
        y, x = divmod(i, width)
        options = []
        if y == 0:
            options.append(tuple(i + k * width for k in range(height)))
        if x + height <= width:
            options.append(tuple(range(i, i + height)))
        for tile in options:
            if any(owners[j] != -1 for j in tile):
                continue
            for j in tile:
                owners[j] = len(placed)
            placed.append(tile)
            fill()
            placed.pop()
            for j in tile:
                owners[j] = -1

    fill()
    return oriented, orbits


def word_gf(s, variable, marker):
    denominator = 1 - variable - variable ** (s + 1)
    return ((1 + variable**s * (1 - marker))
            / (denominator - (1 - variable) * variable**s * marker))


def orbit_gf(s, marker):
    half = word_gf(s, z**2, marker**2)
    empty_or_ends_a = 1 + z**2 * half
    ends_b = half - empty_or_ends_a
    palindrome = (empty_or_ends_a + marker * ends_b + z * half
                  + z**s * (empty_or_ends_a + marker**2 * ends_b))
    return (word_gf(s, z, marker) + palindrome) / 2 - z**s


def coefficients(expr, limit):
    """Divide two polynomials as formal power series, using exact coefficients."""
    num, den = sp.cancel(expr).as_numer_denom()
    num = sp.Poly(num, z)
    den = sp.Poly(den, z)
    result = []
    for degree in range(limit + 1):
        previous = sum(den.nth(k) * result[degree - k]
                       for k in range(1, min(degree, den.degree()) + 1))
        result.append((num.nth(degree) - previous) / den.nth(0))
    return result


def check_boards(limit=12):
    for s in (2, 3, 4):
        counts = [enumerate_board(s, n) for n in range(limit + 1)]
        # A width-n word contains at most floor(n/s) copies of B. Values
        # at more points than the polynomial degree determine every coefficient.
        for marker in range(limit // s + 1):
            predicted = (coefficients(word_gf(s, z, marker), limit),
                         coefficients(orbit_gf(s, marker), limit))
            for n, histograms in enumerate(counts):
                for name, histogram, values in zip(
                        ("fixed frame", "orbits"), histograms, predicted):
                    assert all(j % (s - 1) == 0 for j in histogram)
                    actual = sum(m * marker ** (j // (s - 1))
                                 for j, m in histogram.items())
                    assert actual == values[n], (s, n, name, histogram, marker)
        print(f"s={s}, widths 0..{limit}: {sum(c[0].total() for c in counts)} "
              f"tilings and {sum(c[1].total() for c in counts)} symmetry classes")


def check_printed_equations():
    def d(s):
        return 1 - z - z ** (s + 1)

    def oriented(s, k):
        return z ** (s * (k + 1)) * (1 - z) ** (k - 1) / d(s) ** (k + 1)

    def one_pair_orbits(s):
        return z ** (2 * s) * (1 / d(s)**2 + 1 / d(s).subs(z, z**2)) / 2

    c5 = z**4 * (1 + z + z**2) * (1 - z)**2 / ((1 - z**2 - z**6) * d(2)**2)
    c10 = -z**3 + (1 / (1 - z - z**3) +
                   (1 + z + z**3) / (1 - z**2 - z**6)) / 2
    c11 = -z**3 + ((1 + z**3) / d(3) +
                   (1 + z + z**3 + z**7) / d(3).subs(z, z**2)) / 2
    c12 = z**2 / 2 * ((1 - z) / d(3)**2 + 1 / d(3) +
                      z**4 / d(3).subs(z, z**2))
    factor4 = (1 - z + z**2) * (1 - z**2 - z**3)
    c19 = -z**4 + (
        -(1 - 3*z - 3*z**2 + 2*z**3) / (1 - z**2 + z**4)
        + (3 - 2*z) / (1 - z + z**2)
        + (8 + 4*z + 5*z**2 + 6*z**3 + 3*z**4 + 5*z**5) / (1 - z**4 - z**6)
        + (4 + 6*z + 5*z**2) / (1 - z**2 - z**3)
    ) / 14
    c20 = (z**8 * (1 + z + z**2 + z**3 + z**4) * (z - 1)**2
           / ((z**4 - z**2 + 1) * (1 - z**6 - z**4) *
              (z**2 - z + 1)**2 * (z**3 + z**2 - 1)**2))
    identities = {
        "Conjecture 1": (oriented(2, 1), z**4 / d(2)**2),
        "Conjecture 2": (oriented(2, 2), z**6 * (1 - z) / d(2)**3),
        "Conjecture 5": (one_pair_orbits(2), c5),
        "Conjecture 10": (orbit_gf(3, 1), c10),
        "Conjecture 11": (orbit_gf(3, 0), c11),
        "Conjecture 12, exact error": (c12 - one_pair_orbits(3), z**2 / d(3)),
        "Conjecture 13": (oriented(4, 1), z**8 / factor4**2),
        "Conjecture 14": (oriented(4, 2), z**12 * (1 - z) / factor4**3),
        "Conjecture 19": (orbit_gf(4, 0), c19),
        "Conjecture 20": (one_pair_orbits(4), c20),
    }
    for name, (left, right) in identities.items():
        assert sp.cancel(left - right) == 0, name
    assert coefficients(c12, 2)[2] == 1
    assert coefficients(one_pair_orbits(3), 12)[6:] == [1, 1, 2, 2, 4, 6, 10]
    print("Printed rational identities and the exact discrepancy in (36) verified.")


if __name__ == "__main__":
    check_boards()
    check_printed_equations()
