"""Exact full-2-descent tests for the Nakao pencil.

Every advertised local image has a full basis of actual local Kummer
images. Failure to find enough generators causes a skipped fibre, never
a conclusion of insolubility. Python 3.10+, standard library.
"""
from math import gcd, isqrt
from functools import lru_cache
import itertools, json, sys, time


@lru_cache(maxsize=100000)
def factors(n):
    n = abs(n)
    if n == 0:
        raise ValueError("zero factor")
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        out.append(n)
    return tuple(out)


def basis(rows):
    b = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i not in b:
                b[i] = r
                break
            r ^= b[i]
    return b


def orth(rows, d):
    b = basis(rows)
    for j in range(d):
        if j in b:
            continue
        v = 1 << j
        for i in sorted(b):
            if (v & b[i]).bit_count() % 2:
                v |= 1 << i
        yield v


def vp(x, p):
    if x == 0:
        raise ValueError("v(0)")
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j, x


def sqclass(x, p):
    if not p:
        return int(x < 0)
    j, unit = vp(x, p)
    if p == 2:
        return (j&1) | (0, 0, 0, 2, 0, 4, 0, 6)[unit % 8]
    return (j&1) | (2 if pow(unit, (p-1)//2, p) == p-1 else 0)


def dim(p):
    return 1 if not p else 3 if p == 2 else 2


def pair(u, v, p):
    return sqclass(u, p) | (sqclass(v, p) << dim(p))


def image_x(A, B, p, x, den=1):
    # x/den on y^2 = X(X+A)(X+B), returning the first two square classes.
    if x == 0:
        return pair(A*B, A, p)
    if x == -A*den:
        return pair(-A, A*(A-B), p)
    if x == -B*den:
        return pair(-B, A-B, p)
    cs = [sqclass(z * den, p) for z in (x, x + A*den, x + B*den)]
    if cs[0] ^ cs[1] ^ cs[2]:
        return None
    return cs[0] | cs[1] << dim(p)


def trials(A, B, p):
    for x in (0, -A, -B):
        yield x, 1
    if p == 0:
        return
    m = max(vp(z, p)[0] for z in (A, B, A-B))
    if p == 2:
        for z in range(1, 16, 2):
            yield z, 4
    units = tuple(range(1, 17, 2)) if p == 2 else tuple(range(1, min(40, p)))
    for j in range(m+4):
        for root in (0, -A, -B):
            for u in units:
                yield root+(p**j)*u, 1
    # For a large prime where the first small residues do not span.
    if p > 40:
        for j in range(m+2):
            for root in (0, -A, -B):
                for u in range(40, min(200, p)):
                    yield root+(p**j)*u, 1


def local(A, B, p):
    generators = []
    for x, den in trials(A, B, p):
        v = image_x(A, B, p, x, den)
        if not v:
            continue
        if len(basis([u[2] for u in generators] + [v])) > len(generators):
            generators.append((x, den, v))
            if len(generators) == dim(p):
                return generators
    return None


def fibre(n, a, b):
    if b <= 0 or gcd(a,b) != 1 or a in (0, b, -b):
        raise ValueError("bad slope")
    H = a*a-2*a*b-b*b
    K = (a-b)**2 + 2*b*b
    G = 3*a*a + 2*a*b + b*b
    U = a*(a+b)
    V = b*(a-b)
    A, B = n*U*K, n*V*G
    if A-B != n*H**2:
        raise ArithmeticError("bad pencil invariant")
    return A, B, -U*V, n*U*H, (n, a, b, a+b, a-b, H, K, G)


def analyse(n, a, b, early=True):
    A, B, c, d, terms = fibre(n, a, b)
    primes = sorted({2}.union(*(factors(x) for x in terms)))
    gens = [-1, *primes]
    l = len(gens)
    constraints, blocks = [], []
    for p in [0, *primes]:
        group = local(A, B, p)
        if group is None:
            return -1, p
        rows = [v[2] for v in group]
        target = pair(c, d, p)
        if len(basis(rows+[target])) != dim(p):
            return 0, p
        sd = dim(p)
        images = [sqclass(i,p) for i in gens]
        columns = images + [z << sd for z in images]
        for r in orth(rows, 2 * sd):
            constraints.append(sum(1<<i for i, z in enumerate(columns)
                                   if (z & r).bit_count()%2))
        blocks.append((p, group, target))
    count = 2*l-len(basis(constraints))
    if count < 2:
        raise ArithmeticError((n,a,b,'missing rational two torsion'))
    if count <= 3 or not early:
        return count, dict(n=n, a=a, b=b, A=A, B=B, m=[c,d], gens=gens,
                           local=blocks, constraints=constraints, dimension=count)
    return count, None


def slopes(H):
    for h in range(2, H+1):
        for i in range(1, h):
            if gcd(i,h)!=1:
                continue
            yield h, i
            yield i, h
            yield -h, i
            yield -i, h


def screen(n,a,b,primes):
    # Necessary tests at p|n where the two quadrics are nonsingular after
    # projection. Other reductions are left entirely to the full local test.
    H = a*a-2*a*b-b*b
    G = 3*a*a+2*a*b+b*b
    K = (a-b)**2+2*b*b
    for p in primes:
        if (G*K*H*a*b*(a+b)*(a-b))%p:
            if pow((-G*H)%p,(p-1)//2,p)==p-1 or pow(K*H%p,(p-1)//2,p)==p-1:
                return False
    for x in (a+b, a-b, H):
        if any(p%4==3 and vp(x,p)[0]%2 for p in factors(x)):
            return False
    return True


def find(n, bound=75):
    ff=factors(n)
    stats={}
    for a,b in slopes(bound):
        if not screen(n,a,b,ff):
            continue
        sel, cert=analyse(n,a,b)
        stats[sel]=stats.get(sel,0)+1
        if sel in (2,3):
            return cert,stats
    return None,stats


if __name__ == '__main__':
    bound = int(sys.argv[1])
    for arg in sys.argv[2:]:
        n=int(arg)
        start=time.monotonic()
        cert,stats=find(n,bound)
        print(n, (cert['a'],cert['b'],cert['dimension']) if cert else None,
              stats, round(time.monotonic()-start,3),flush=True)
        if cert:
            with open(f"cert-{n}.json",'w',encoding='ascii') as stream:
                json.dump(cert,stream,separators=(',',':'))
