"""Exact finite check for reciprocal subset sums (Erdos problem 321)."""
from collections import defaultdict
from itertools import combinations, product
from math import lcm


WITNESS_54 = (
    1, 2, 4, 8, 9, 13, 17, 18, 19, 22, 23, 25, 26, 28, 29, 31,
    32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54,
)

# Every omitted denominator is allowed in the cardinality upper bound.
# This choice of core makes the search small; its derivation is unnecessary.
CORE = (
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20,
    21, 22, 24, 26, 27, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45,
    48, 52, 54, 55, 56, 60,
)


def peel(denominators):
    """Remove terms forced to have coefficient zero in every signed relation."""
    remaining = set(denominators)
    primes = (61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2)
    while True:
        old_size = len(remaining)
        for prime in primes:
            common = lcm(*remaining)
            if common % prime:
                continue
            active = [d for d in sorted(remaining) if (common // d) % prime]
            if len(active) > 8:
                continue
            allowed = set()
            for signs in product((-1, 0, 1), repeat=len(active)):
                total = sum(s * (common // d) for d, s in zip(active, signs))
                if total % prime == 0:
                    allowed.update(d for d, s in zip(active, signs) if s)
            remaining.difference_update(set(active) - allowed)
        if len(remaining) == old_size:
            return tuple(sorted(remaining))


def dissociated(denominators):
    """An integer bit at position x represents the attainable subset sum x."""
    common = lcm(*denominators)
    sums = 1
    for d in sorted(denominators, reverse=True):
        shifted = sums << (common // d)
        if shifted & sums:
            return False
        sums |= shifted
    return True


def short_relations(core):
    """Find forbidden supports by matching signed sums on up to three terms."""
    common = lcm(*core)
    weights = [common // d for d in core]
    buckets = defaultdict(list)
    cuts = set()
    for size in (1, 2, 3):
        signs = [(1,) + tail for tail in product((-1, 1), repeat=size - 1)]
        for indices in combinations(range(len(core)), size):
            mask = sum(1 << i for i in indices)
            for pattern in signs:
                total = abs(sum(weights[i] * s for i, s in zip(indices, pattern)))
                if total == 0:
                    cuts.add(mask)
                    continue
                for other in buckets[total]:
                    if mask & other == 0:
                        cuts.add(mask | other)
                buckets[total].append(mask)
    minimal = []
    for mask in sorted(cuts, key=lambda m: (m.bit_count(), m)):
        if all(mask & old != old for old in minimal):
            minimal.append(mask)
    return minimal


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def has_admissible_subset(core, size):
    """Return whether any subset of the given cardinality survives exact checks."""
    calls = 0
    exact_checks = 0

    def exact(mask):
        nonlocal exact_checks
        exact_checks += 1
        return dissociated([core[b.bit_length() - 1] for b in bits(mask)])

    def search(selected, available, cuts, need):
        nonlocal calls
        calls += 1
        if need < 0 or available.bit_count() < need:
            return False
        if any(m == 0 for m in cuts):
            return False
        if need == 0:
            return exact(selected)
        # A singleton cut forces its only still-undecided element out.
        forbidden = 0
        for mask in cuts:
            if mask & (mask - 1) == 0:
                forbidden |= mask
        available &= ~forbidden
        if forbidden:
            cuts = [m for m in cuts if m & forbidden == 0]
        count = available.bit_count()
        if count < need:
            return False
        if count == need:
            return not cuts and exact(selected | available)
        if not cuts:
            return any(exact(selected | sum(choice))
                       for choice in combinations(bits(available), need))

        # Disjoint forbidden supports each require a different exclusion.
        occupied = 0
        packed = 0
        scores = {}
        for mask in cuts:
            if mask & occupied == 0:
                occupied |= mask
                packed += 1
                if count - packed < need:
                    return False
            weight = 1 << (6 - mask.bit_count())
            for bit in bits(mask):
                scores[bit] = scores.get(bit, 0) + weight
        pivot = max(scores, key=scores.get)
        rest = available ^ pivot

        # Including the pivot shortens the cuts. Excluding it satisfies them.
        shorter = sorted((m & ~pivot for m in cuts), key=int.bit_count)
        if search(selected | pivot, rest, shorter, need - 1):
            return True
        return search(selected, rest, [m for m in cuts if m & pivot == 0], need)

    cuts = short_relations(core)
    possible = search(0, (1 << len(core)) - 1, cuts, size)
    return possible, len(cuts), calls, exact_checks


def main():
    witness = WITNESS_54 + (57, 58, 59, 61, 62)
    for values in (CORE, witness):
        if tuple(sorted(set(values))) != values or not all(1 <= d <= 62 for d in values):
            raise ValueError("invalid denominator set")
    reduced = peel(witness)
    if not dissociated(reduced):
        raise ValueError("invalid lower witness")
    print(f"Lower witness has {len(witness)} elements; reduced witness {reduced}.", flush=True)

    possible, cuts, calls, leaves = has_admissible_subset(CORE, 20)
    if possible:
        raise ValueError("found an admissible 20-element subset of the core")
    print(f"No admissible 20-subset among {len(CORE)} core denominators. "
          f"Initial forbidden supports: {cuts}. Search nodes: {calls}. "
          f"Exact subset-sum checks: {leaves}.")
    for n in range(55, 63):
        upper = n - sum(d <= n for d in CORE) + 19
        lower = sum(d <= n for d in witness)
        if lower != upper:
            raise ValueError(f"bounds do not match at {n}: {lower}, {upper}")
        print(f"R({n}) = {lower}")


if __name__ == "__main__":
    main()
