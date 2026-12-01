"""Finite verification for oeis-a000009. See the accompanying README."""

def strict_partition_counts(limit):
    """Coefficient of x^n in the product of 1 + x^k for 1 <= k <= limit."""
    counts = [1] + [0] * limit
    for part in range(1, limit + 1):
        for total in range(limit, part - 1, -1):
            counts[total] += counts[total - part]
    return counts


def check_small_sums(counts, limit):
    values = sorted({x for x in counts[1:] if x <= limit})
    found = set()

    def visit(start, chosen, total):
        found.add(total)
        for index in range(start, len(values)):
            x = values[index]
            if total + x > limit:
                break
            if all(x % previous for previous in chosen):
                visit(index + 1, chosen + [x], total + x)

    visit(0, [], 0)
    assert found == set(range(limit + 1))


def check_partition_sums():
    counts = strict_partition_counts(10_000)
    check_small_sums(counts, 51)
    selected = []
    sums = {0}
    for x in counts[10:43]:
        if all(x % previous for previous in selected):
            selected.append(x)
            sums |= {s + x for s in sums}
    low, high = 52, 3906
    assert len(selected) == 18 and all(s in sums for s in range(low, high + 1))
    # [low, high] and its translation by x overlap or touch for each addition.
    for x in counts[43:]:
        if x <= high - low + 1 and all(x % previous for previous in selected):
            selected.append(x)
            high += x
    # The one-way divisibility test above is valid because values increase.
    assert all(a < b for a, b in zip(selected, selected[1:]))
    assert high >= 10**76
    print(f'A000009, selected terms: {len(selected)}; covered: 1..{high}')
    print('Example for 2026:', [counts[n] for n in (21, 31, 43)])


if __name__ == "__main__":
    check_partition_sums()
