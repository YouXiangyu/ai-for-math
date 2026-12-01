"""Exact maximum clique calculation for index-one equidistant permutation arrays.

Run: python exact_arrays.py 3 4 5 6
The first permutation may be normalized to the identity by relabeling symbols.
Conjugation then permits one representative for each cycle type of the second.
Coloring upper bounds are recomputed from the graph at each search node.
"""
import argparse
from itertools import permutations
import json
from time import monotonic


def agrees_once(a, b):
    return sum(x == y for x, y in zip(a, b)) == 1


def cycle_type(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i in seen:
            continue
        j = i
        length = 0
        while j not in seen:
            seen.add(j)
            length += 1
            j = p[j]
        parts.append(length)
    return tuple(sorted(parts))


def calculate(n):
    started = monotonic()
    identity = tuple(range(n))
    vertices = [p for p in permutations(identity) if agrees_once(p, identity)]
    neighbors = [0] * len(vertices)
    for i, a in enumerate(vertices):
        for j in range(i):
            if agrees_once(a, vertices[j]):
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
    representatives = {}
    for i, row in enumerate(vertices):
        representatives.setdefault(cycle_type(row), i)

    def process(i):
        best = [i]
        visited = 0

        def search(mask, chosen):
            nonlocal best, visited
            visited += 1
            if len(chosen) > len(best):
                best = chosen.copy()
            if not mask:
                return
            order = []
            upper = []
            remaining = mask
            color = 0
            while remaining:
                color += 1
                available = remaining
                while available:
                    bit = available & -available
                    j = bit.bit_length() - 1
                    order.append(j)
                    upper.append(color)
                    remaining ^= bit
                    available ^= bit
                    available &= ~neighbors[j]
            for j, colors in zip(reversed(order), reversed(upper)):
                if len(chosen) + colors <= len(best):
                    return
                search(mask & neighbors[j], chosen + [j])
                mask ^= 1 << j

        search(neighbors[i], [i])
        return best, visited

    best = []
    cases = []
    for kind, rep in representatives.items():
        clique, nodes = process(rep)
        if len(clique) > len(best):
            best = clique
        cases.append(dict(cycle_type=kind, optimum_with_identity=1+len(clique), search_nodes=nodes))
    witness = [identity] + [vertices[i] for i in best]
    assert all(agrees_once(a,b) for i,a in enumerate(witness) for b in witness[:i])
    return dict(n=n, exact_maximum=len(witness), candidates=len(vertices), cases=cases,
                witness=witness, seconds=round(monotonic()-started, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, nargs="+")
    args = parser.parse_args()
    for n in args.n:
        print(json.dumps(calculate(n), separators=(",", ":")), flush=True)
