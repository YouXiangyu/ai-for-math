"""Generate posets up to isomorphism and compute exact balance counts to n=7."""

from collections import defaultdict
from itertools import permutations, product


def canonical(predecessors):
    """Try only relabelings compatible with the down-set and up-set sizes."""
    classes = defaultdict(list)
    for vertex, down in enumerate(predecessors):
        up_size = sum(bool(other & (1 << vertex)) for other in predecessors)
        classes[down.bit_count(), up_size].append(vertex)
    groups = [permutations(classes[key]) for key in sorted(classes)]
    best = None
    for ordered_groups in product(*groups):
        order = [v for group in ordered_groups for v in group]
        rows = tuple(sum(1 << i for i, v in enumerate(order) if predecessors[w] & (1 << v))
                     for w in order)
        if best is None or rows < best:
            best = rows
    return best


def add_maximum(posets):
    result = set()
    for pred in posets:
        for ideal in range(1 << len(pred)):
            if all(down & ~ideal == 0 for i, down in enumerate(pred) if ideal & (1 << i)):
                result.add(canonical((*pred, ideal)))
    return result


def balance_counts(pred):
    n = len(pred)
    before = [[0] * n for _ in pred]
    total = 0

    def visit(order, used):
        nonlocal total
        if len(order) == n:
            total += 1
            for j, right in enumerate(order):
                for left in order[:j]:
                    before[left][right] += 1
            return
        for i, down in enumerate(pred):
            if not used & (1 << i) and down & ~used == 0:
                visit(order + (i,), used | (1 << i))

    visit((), 0)
    best = max(min(before[x][y], total - before[x][y])
               for y in range(1, n) for x in range(y))
    return best, total


def main():
    posets = {(0,)}
    nonchains = tight = 0
    for n in range(2, 8):
        posets = add_maximum(posets)
        this_tight = 0
        for pred in posets:
            best, total = balance_counts(pred)
            if total == 1:
                continue
            assert 3 * best >= total
            this_tight += 3 * best == total
            nonchains += 1
        tight += this_tight
        print(f'n={n}: {len(posets)} posets, {this_tight} attain exactly 1/3')
    assert (nonchains, tight) == (2443, 19)
    print(f'{nonchains} nonchains, {tight} tight, zero counterexamples')


if __name__ == '__main__':
    main()
