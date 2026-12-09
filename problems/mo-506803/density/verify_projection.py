"""Verify the projected formula on existing certificates, and local progression data.

Run python -B verify_projection.py. No slope search and no file output.
"""
import json
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
base = Path(__file__).resolve().parent.parent / "selmer"
sys.path.insert(0, str(base))
from audit import actual, code, span, verify  # Exact supplied point checks only.


def require(ok, *values):
    if not ok:
        raise ArithmeticError(values)


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return pivots


def kernel(rows, size):
    pivots = basis(rows)
    result = []
    for i in range(size):
        if i in pivots:
            continue
        x = 1 << i
        for j in sorted(pivots):
            if (x & pivots[j]).bit_count() % 2:
                x ^= 1 << j
        result.append(x)
    return result


def combine(mask, images):
    out = 0
    for i, value in enumerate(images):
        if mask >> i & 1:
            out ^= value
    return out


def hilbert(a, b, p):
    if p == 0:
        return a & b
    if p == 2:
        return ((a >> 1 & b >> 1) ^ (a >> 2 & b) ^ (b >> 2 & a)) & 1
    return ((a >> 1 & b) ^ (b >> 1 & a) ^
            ((p >> 1) & (a >> 1) & (b >> 1))) & 1


def odd_rule(A, B, H, p, c, d):
    if not A % p:
        if code(B, p) == 0 or code(A, p) >= 2:
            return c ^ d == (c >> 1) * code(B, p)
    elif not B % p:
        if code(A, p) == 0 or code(B, p) >= 2:
            return d == (c >> 1) * code(A, p)
    elif not H % p:
        if code(-A, p) == 0:
            return c == 0
    return c < 2 and d < 2


def certificate(entry):
    size, _ = verify(entry)  # Full descent, including the local point checks.
    n, a, b = (entry[k] for k in ("n", "a", "b"))
    U, V = a * (a + b), b * (a - b)
    H = (a - b) ** 2 - 2*b*b
    A, B = n*U*(H + 4*b*b), n*V*(4*a*a - H)
    places = sorted(map(int, entry["local"]))
    generators = [-1] + places[1:]
    length = len(generators)
    z_rows, d_rows, blocks = [], [], []
    sum_u = 0
    odd_checks = 0
    for p in places:
        width = 1 if p == 0 else 3 if p == 2 else 2
        local = span(actual(Fraction(*pair), A, B, p)
                     for pair in entry["local"][str(p)])
        if p > 2 and n % p:
            expected = {8*c + d for c in range(4) for d in range(4)
                        if odd_rule(A, B, H, p, c, d)}
            require(local == expected, "odd formula", n, a, b, p)
            odd_checks += 1
        lifts = {}
        for pair in local:
            c, d = pair >> 3, pair & 7
            w = c ^ d
            require(hilbert(d, w, p) == hilbert(code(A, p), w, p),
                    "Steinberg", n, p, c, d)
            lifts[w] = d
        sum_u += len(basis(lifts))
        vals = [code(s, p) for s in generators]
        for h in kernel(lifts, width):
            z_rows.append(sum(((x & h).bit_count() & 1) << i
                              for i, x in enumerate(vals)))
        for h in lifts:
            d_rows.append(sum(hilbert(x, h, p) << i for i, x in enumerate(vals)))
        blocks.append((p, lifts, vals))

    z = kernel(z_rows, length)
    dim_d = len(kernel(d_rows, length))
    require(dim_d == length - sum_u + len(z), "dimension of D", n)
    beta = [0] * len(z)
    for p, lifts, vals in blocks:
        vectors = [combine(u, vals) for u in z]
        for i, x in enumerate(vectors):
            beta[i] ^= sum(hilbert(lifts[x], y, p) << j
                           for j, y in enumerate(vectors))
    for i, row in enumerate(beta):
        require(not (row >> i & 1), "diagonal", n, i)
        for j in range(i):
            require((row >> j ^ beta[j] >> i) & 1 == 0, "symmetry", n, i, j)
    beta_rank = len(basis(beta))
    require(beta_rank % 2 == 0, "rank parity", n)
    dim = len(z) + dim_d - beta_rank
    require(1 << dim == size, "projected versus full descent", n, dim, size)
    return (len(z), dim_d, beta_rank, dim), odd_checks


def fibre(a, b, n):
    u = a*(a+b)
    v = b*(a-b)
    h = (a-b)**2 - 2*b*b
    return n*u*(h+4*b*b), n*v*(4*a*a-h), -u*v, n*u*h


def check_projection(a, b, n, p):
    A, B, c, d = fibre(a, b, n)
    xs = [0, -A]
    if p == 2:
        xs += {1: [Fraction(5, 4)], 5: [Fraction(5, 4)],
               3: [-2], 7: [Fraction(5, 4), -6]}[n % 8]
    local = span(actual(x, A, B, p) for x in xs)
    projected = {pair >> 3 ^ (pair & 7) for pair in local}
    require(len(local) == len(projected) == (8 if p == 2 else 4),
            "projection", a, b, n, p)
    require((code(c, p)*8+code(d, p)) in local, "covering", a, b, n, p)


def check_progression():
    exceptions = []
    checked = 0
    for p in range(7, 577, 2):
        if p == 29 or any(p % j == 0 for j in range(2, int(p**0.5)+1)):
            continue
        squares = {x*x % p for x in range(1, p)}
        nr = next(x for x in range(1, p) if x not in squares)
        good = []
        for k in range(2, p-1):
            v = k - 1
            h, K, G = v*v-2, v*v+2, 3*k*k+2*k+1
            if (-G*h % p in squares and K*h % p in squares
                    and v*h % p != 0 and v*h % p not in squares):
                good.append(k)
        if not good:
            exceptions.append(p)
        for cofactor in (1, nr):
            if good:
                a, b = good[0], 1
            elif p == 7:
                a, b = 1, 49*nr
            else:
                require(p in (17, 41, 97), "unexpected exception", p)
                k = next(k for k in range(p) if ((k-1)**2-2) % p == 0)
                require((k-1) % p not in squares, "fourth power", p)
                b = 1
                a = next(a for a in range(k, p*p, p)
                         if (((a-1)**2-2)//p * cofactor*a*(a+1)) % p in squares)
            check_projection(a, b, p*cofactor, p)
            checked += 1
    require(exceptions == [7, 17, 41, 97], exceptions)
    for n in (1, 3, 5, 7):
        for unit in (1, 3, 5, 7):
            if n in (3, 7) and unit % 4 != {3: 1, 7: 3}[n]:
                continue
            for a in (1, 5):
                check_projection(a, 128*unit, n, 2)
                checked += 1
    for a in (1, 2):
        for n, b, e in [(1, 9*a, 1), (2, 3*a, 2),
                        (3, 27*a, 1), (6, 6*a, 1)]:
            A, B, c, d = fibre(a, b, n)
            G = 3*a*a + 2*a*b + b*b
            require(G % (3**e) == 0 and G // (3**e) % 3 == n // gcd(n, 3) % 3,
                    "table at 3", a, b, n, G)
            if n % 3 == 0:
                check_projection(a, b, n, 3)
            else:
                require(odd_rule(A, B, (a-b)**2-2*b*b, 3, code(c, 3), code(d, 3)),
                        "local at 3", a, b, n)
            checked += 1
    return exceptions, checked


if __name__ == "__main__":
    print("ordinary residue exceptions and local checks:", check_progression())
    histogram = Counter()
    checks = 0
    entries = json.loads((base / "witnesses.json").read_text(encoding="utf8"))
    for entry in entries:
        dimensions, count = certificate(entry)
        histogram[dimensions] += 1
        checks += count
    print("existing certificates:", len(entries), "odd-place comparisons:", checks)
    print("(dim Z, dim D, rank beta, dim Sel2) and multiplicities:")
    for key, count in sorted(histogram.items()):
        print(key, count)
