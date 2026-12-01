"""Check the three-row rational identities and enumerate boards geometrically."""

from collections import Counter

import sympy as sp


def generating_functions(x, y):
    """Series for identity, row reflection, column reflection, and half-turn."""
    b = x + x**2 / (1 - x*y)
    transfer = sp.Matrix([[x*y**2, 2*b*y], [x*y, b*(1 + y)]])
    endings = sp.Matrix([[x, 2*b]]) * (sp.eye(2) - transfer).inv()
    neutral, colored = map(sp.cancel, endings)
    e, c = (v.subs({x: x**2, y: y**2}, simultaneous=True)
            for v in (neutral, colored))
    identity = 1 + neutral + colored
    rows = 1 + x / (1 - x*y**2)
    columns = (1 + x + 2*b + e*(y**2 + x*y**4 + 2*b*y**2)
               + c*(y + x*y**2 + b*(y**2 + 1)))
    turn = 1 + x + e*(y**2 + x*y**4) + c*(1 + x*y**2)
    return tuple(map(sp.cancel, (identity, rows, columns, turn)))


def enumerate_board(n):
    """Return independent histograms for each symmetry and for orbit representatives."""
    width = 2*n
    size = 3*width
    indices = range(size)
    partner = [-1]*size
    transforms = []
    for flip_rows, flip_columns in ((False, False), (True, False),
                                    (False, True), (True, True)):
        mapping = []
        for i in indices:
            r, c = divmod(i, width)
            mapping.append((2-r if flip_rows else r)*width
                           + (width-1-c if flip_columns else c))
        transforms.append(mapping)

    fixed = [Counter() for _ in transforms]
    orbit_histogram = Counter()

    def visit():
        try:
            i = partner.index(-1)
        except ValueError:
            # Label each tile by its smaller cell index.
            labels = [min(j, partner[j]) for j in indices]
            junctions = 0
            for r in range(2):
                for col in range(width-1):
                    a = r*width + col
                    incident = {labels[a], labels[a+1], labels[a+width], labels[a+width+1]}
                    junctions += len(incident) == 4
            original = tuple(partner)
            images = [tuple(mapping[partner[mapping[j]]] for j in indices)
                      for mapping in transforms]  # all four maps are involutions
            for counts, other in zip(fixed, images):
                if other == original:
                    counts[junctions] += 1
            if original == min(images):
                orbit_histogram[junctions] += 1
            return

        r, c = divmod(i, width)
        neighbors = []
        if c+1 < width:
            neighbors.append(i+1)
        if r+1 < 3:
            neighbors.append(i+width)
        for j in neighbors:
            if partner[j] == -1:
                partner[i], partner[j] = j, i
                visit()
                partner[i] = partner[j] = -1

    visit()
    return [*fixed, orbit_histogram]


def check_prefix(expr, histograms, x, y):
    """For H built from the boards, prove denom*H = numer modulo x**len(H)."""
    num, den = sp.fraction(sp.cancel(expr))
    num, den = sp.Poly(num, x), sp.Poly(den, x)
    observed = [sum(count*y**power for power, count in h.items()) for h in histograms]
    for n in range(len(observed)):
        product = sum(den.nth(i)*observed[n-i] for i in range(min(n, den.degree())+1))
        assert sp.expand(product - num.nth(n)) == 0, n


def main():
    x, y = sp.symbols("x y")
    fixed = generating_functions(x, y)
    identity = fixed[0]
    d = 1 - x - x**2
    one = 2*x**2*(3 + 3*x - 3*x**2 - 2*x**3)/d**2
    two = x**2 + 2*x**3*(6 + 11*x - 9*x**2 - 12*x**3 - x**4 + x**5)/d**3
    assert sp.cancel(sp.diff(identity, y).subs(y, 0) - one) == 0
    assert sp.cancel(sp.diff(identity, y, 2).subs(y, 0)/2 - two) == 0
    # In x = z**2 units, the printed equation (16) is x times the correction.
    assert one.series(x, 0, 3).coeff(x, 2) == 6
    assert (x*one).series(x, 0, 3).coeff(x, 2) == 0

    orbit = sum(fixed)/4
    listed = ((1 - 3*x - 4*x**2 + 10*x**3 - 4*x**5 + x**6)
              / ((1-x)*(1-4*x+x**2)*(1-4*x**2+x**4)))
    assert sp.cancel(orbit.subs(y, 1) - listed) == 0
    eq26 = (1/(4*(1-x)) + (1+2*x-x**3)/(2*(1-4*x**2+x**4))
            + (1-x)/(4*(1-4*x+x**2)))
    assert sp.cancel(eq26 - listed) == 0
    boards = [enumerate_board(n) for n in range(8)]
    for series, counts_by_length in zip((*fixed, orbit), zip(*boards)):
        check_prefix(series, counts_by_length, x, y)
    print("Widths 0,2,...,14: all junction histograms agree for four symmetries and orbits.")
    print("Tilings per width:", [sum(hist[0].values()) for hist in boards])
    print("Orbits per width:", [sum(hist[-1].values()) for hist in boards])
    print("Exact identities verified: corrected (16), (17), and the A232622 specialization.")


if __name__ == "__main__":
    main()
