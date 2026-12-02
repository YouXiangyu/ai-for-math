"""Independent, standard-library checks of the chord proof of OEIS A006415.

Run python -B check_chords.py. No input files, network, or project imports.
The finite object cross-check supplements the proof in proof.md.
"""
from collections import Counter
from itertools import combinations
from math import comb


def pairings(points):
    if not points:
        yield ()
        return
    for index in range(1, len(points)):
        for rest in pairings(points[1:index] + points[index + 1:]):
            yield ((points[0], points[index]),) + rest


def cross(a, b):
    # Also works for polygon edges with an endpoint in common.
    return a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1]


def crossing_connected(chords):
    seen = {0}
    todo = [0]
    while todo:
        chord = chords[todo.pop()]
        for j, other in enumerate(chords):
            if j not in seen and cross(chord, other):
                seen.add(j)
                todo.append(j)
    return len(seen) == len(chords)


def involution(size, edges):
    result = list(range(size))
    for i, j in edges:
        result[i], result[j] = j, i
    return result


def cycles(p):
    owner = [-1] * len(p)
    count = 0
    for i in range(len(p)):
        if owner[i] >= 0:
            continue
        j = i
        while owner[j] < 0:
            owner[j] = count
            j = p[j]
        count += 1
    return count, owner


def orbit_connected(r, a):
    seen = {0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in (r[i], a[i]):
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == len(r)


def brute_splits(r, a, vertex, early_exit):
    result = set()
    for u, v in combinations(range(len(r)), 2):
        if vertex[u] != vertex[v]:
            continue
        r[u], r[v] = r[v], r[u]
        connected = orbit_connected(r, a)
        r[u], r[v] = r[v], r[u]
        if not connected:
            result.add((u, v))
            if early_exit:
                break
    return result


def closed_intervals(a, b):
    # The interval (i,j] yields the vertex cut between b(i) and b(j).
    result = set()
    for i, j in combinations(range(len(a)), 2):
        if all(i < a[h] <= j for h in range(i + 1, j + 1)):
            result.add(tuple(sorted((b[i], b[j]))))
    return result


def edges_on_positions(chords, positions):
    return tuple((positions[i], positions[j]) for i, j in chords)


def object_check(n):
    size = 2 * n + 6
    red_templates = tuple(pairings(tuple(range(6))))
    blue_templates = [blue for blue in pairings(tuple(range(2 * n)))
                      if not any(cross(i, j) for i, j in combinations(blue, 2))]
    candidates = toroidal = valid = red_rooted = cuts_compared = 0
    signatures = set()
    for redpos in combinations(range(size), 6):
        bluepos = tuple(i for i in range(size) if i not in redpos)
        for blue_template in blue_templates:
            blue = edges_on_positions(blue_template, bluepos)
            b = involution(size, blue)
            r = [(b[i] + 1) % size for i in range(size)]
            vertices, owner = cycles(r)
            assert vertices == n + 1 and orbit_connected(r, b)
            for red_template in red_templates:
                candidates += 1
                red = edges_on_positions(red_template, redpos)
                a = involution(size, blue + red)
                faces = cycles([r[a[i]] for i in range(size)])[0]
                small = involution(6, red_template)
                assert faces == cycles([(small[i] + 1) % 6 for i in range(6)])[0]
                toroidal += faces == 2
                # Reconstruct the contour from the map, including every root position.
                assert all(r[b[i]] == (i + 1) % size for i in range(size))
                all_cuts = (n <= 2)
                separating = brute_splits(r, a, owner, early_exit=not all_cuts)
                if all_cuts:
                    assert separating == closed_intervals(a, b)
                    cuts_compared += 1
                connected = crossing_connected(blue + red)
                assert connected == (not separating)
                if faces != 2 or not connected:
                    continue
                valid += 1
                if redpos[0] == 0:
                    red_rooted += 1
                    gap = {h: sum(x <= h for x in redpos) - 1 for h in bluepos}
                    support = tuple(sorted(tuple(sorted((gap[i], gap[j]))) for i, j in blue))
                    assert all(i != j for i, j in support)
                    signature = (red_template, support)
                    assert signature not in signatures
                    signatures.add(signature)
    assert size * red_rooted == 6 * valid
    assert valid == irvine(n)
    return candidates, toroidal, valid, red_rooted, cuts_compared


def polygon_check():
    # Enumerate supports directly. Between gap i and gap j the red ends on
    # the clockwise open path are i+1,...,j; a crossed red chord has one end inside.
    pairs = tuple(combinations(range(6), 2))
    red_types = []
    for red in pairings(tuple(range(6))):
        a = involution(6, red)
        faces = cycles([(k + 1) % 6 for k in a])[0]
        if faces == 2:
            red_types.append(red)
    assert len(red_types) == 10
    hist = Counter()
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        if any(cross(i, j) for i, j in combinations(edges, 2)):
            continue
        for red in red_types:
            # Double the red/blue positions so all tests use the same cyclic order.
            reds = [(2*i, 2*j) for i, j in red]
            blues = [(2*i+1, 2*j+1) for i, j in edges]
            if crossing_connected(reds + blues):
                hist[len(edges)] += 1
    closed_form = [4, 54, 150, 110]
    predicted = Counter()
    for k in range(7):
        for j, coeff in enumerate(closed_form):
            predicted[k + j] += comb(6, k) * coeff
    assert hist == predicted
    return [hist[k] for k in sorted(hist)]


def irvine(n):
    return sum(a * comb(n + 4, i + 4) for i, a in enumerate((4, 84, 456, 996, 950, 330)))


if __name__ == '__main__':
    print('n / all diagrams / genus one / nonseparable genus one / red-rooted / full cut-set checks')
    for n in range(4):
        print(n, *object_check(n), flush=True)
    print('polynomial in nonempty blue families:', polygon_check())
