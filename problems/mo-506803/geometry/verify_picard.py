"""Recompute H^1(G, Pic(Xbar)) for A^4+B^4+C^4 = 2*n^2*D^4.

Uses only Python and SymPy. No file or network I/O. The proof and conventions
are given in brauer-manin.md. The calculation is independent of n > 0.
"""
from itertools import product
from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form


# Use tD in place of D, with t^2 = n sqrt(2), and zeta a primitive 8th root.
# A line is specified by X_p = zeta^a (tD), X_q = zeta^b X_r, q < r.
lines = list(product(range(3), range(0, 8, 2), range(1, 8, 2)))


def constraints(line):
    p, a, b = line
    q, r = sorted({0, 1, 2} - {p})
    return [(p, 3, a), (q, r, b)]


def consistent_component(edges, start):
    """A nonzero coordinate at 'start' is possible iff all phases agree."""
    phase = {start: 0}
    stack = [start]
    while stack:
        x = stack.pop()
        for u, v, d in edges:
            if x not in (u, v):
                continue
            y, step = (v, -d) if x == u else (u, d)
            candidate = (phase[x] + step) % 8
            if y in phase:
                if phase[y] != candidate:
                    return False
            else:
                phase[y] = candidate
                stack.append(y)
    return True


def intersection(left, right):
    if left == right:
        return -2
    edges = constraints(left) + constraints(right)
    return int(any(consistent_component(edges, x) for x in range(4)))


gram = Matrix([[intersection(i, j) for j in lines] for i in lines])
assert gram == gram.T and all(sum(row) == 12 for row in gram.tolist())
basis = hermite_normal_form(gram)
assert basis.shape == (48, 20)
rows = list(basis.T.rref()[1])
inv = basis[rows, :].inv()
lifts = inv * gram[rows, :]
assert basis * lifts == gram and all(x.is_Integer for x in lifts)
coordinates = lifts[:, rows].inv()
pairing = coordinates.T * gram[rows, rows] * coordinates
assert lifts.T * pairing * lifts == gram and abs(pairing.det()) == 64

# zeta -> zeta^k and t -> zeta^j t. The restriction on j comes from
# t^2 = n sqrt(2) and sqrt(2) = zeta + zeta^(-1).
blocks = []
for k in (1, 3, 5, 7):
    for j in ((0, 4) if k in (1, 7) else (2, 6)):
        perm = [lines.index((p, (k*a + j) % 8, (k*b) % 8))
                for p, a, b in lines]
        assert gram[perm, perm] == gram
        action = lifts[:, perm][:, rows] * coordinates
        assert action * lifts == lifts[:, perm]
        assert all(x.is_Integer for x in action)
        if k == 1 and j == 4:
            assert action.trace() == -4 and (action - eye(20)).rank() == 12
        blocks.append(action - eye(20))

stacked = Matrix.vstack(*blocks)
diagonal = smith_normal_form(stacked, domain=ZZ)
factors = [abs(int(diagonal[i, i])) for i in range(20)]
assert factors == [1]*15 + [2] + [0]*4
print("Picard rank =", basis.cols, "discriminant =", pairing.det())
print("Invariants of t -> -t have rank 8.")
print("Smith diagonal =", factors)
print("Invariant rank = 4; H^1(G, Pic) = Z/2.")
