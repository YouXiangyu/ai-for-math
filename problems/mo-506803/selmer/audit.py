"""Recover the full 2-Selmer size from local x-coordinates without using selmer.py.

No matrix entries, ranks, or prime lists from the search are trusted.
Only Python's integer arithmetic is used. Supply --upper and a certificate file for a longer interval.
"""
import argparse
from collections import Counter
import gzip
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import json


def require(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def divisors(n):
    v = abs(n)
    require(v != 0, 'factor zero')
    out = set()
    q = 2
    while q*q <= v:
        while v % q == 0:
            out.add(q)
            v //= q
        q += 1
    if v > 1:
        out.add(v)
    return out


def eligible(n):
    return (1000 < n and gcd(n,290)==1 and
            all(n%(j*j) for j in range(2,isqrt(n)+1)) and
            all(r*r != n-3*j*j for j in range(isqrt(n//3)+1)
                for r in [isqrt(n-3*j*j)]))


def jacobi(a, n):
    # Binary reciprocity, used only for verified odd primes n.
    a %= n
    sign = 1
    while a:
        while not a % 2:
            a //= 2
            if n % 8 in (3, 5):
                sign *= -1
        if a % 4 == n % 4 == 3:
            sign *= -1
        a,n = n%a,a
    return sign if n==1 else 0


def code(z,p):
    require(z!=0,'unhandled zero')
    if not p:
        return int(z<0)
    z = Fraction(z)
    # z and z.numerator*z.denominator differ by a square.
    z = z.numerator*z.denominator
    parity = 0
    while z%p==0:
        parity ^= 1
        z //= p
    if p==2:
        return (4*parity + 2*((z-1)//2 % 2) + ((z*z-1)//8 % 2))
    return (2*parity + int(jacobi(z,p)==-1))


def actual(x,A,B,p):
    vals = [x, x+A, x+B]
    if 0 in vals:
        i = vals.index(0)
        vals[i] = prod(t for t in vals if t)
    else:
        require(code(prod(vals),p)==0, 'not a local point',p,x)
    u,v,w = [code(t,p) for t in vals]
    require(u^v^w==0,'cubic',p)
    return u*8+v


def span(images):
    s = {0}
    for i in images:
        s |= {j^i for j in s}
    return s


def verify(entry):
    n, a, b = [entry[i] for i in ('n','a','b')]
    require(eligible(n) and b>0 and gcd(a,b)==1,'eligibility',n)
    u, v = a*(a+b), b*(a-b)
    h = (a-b)**2-2*b*b
    k = h+4*b*b
    g = 4*a*a-h
    A,B = n*u*k,n*v*g
    require(A-B==n*h*h and A*B*(A-B)!=0,'singular',n)
    S = [0,*sorted({2} | divisors(A) | divisors(B) | divisors(A-B))]
    require(set(entry['local']) == set(map(str,S)), 'bad support',n,S)
    gens = [-1,*S[1:]]
    left, right = [0]*len(gens), [0]*len(gens)
    for p in S:
        image = span(actual(Fraction(*pair),A,B,p) for pair in entry['local'][str(p)])
        require(len(image)==(2 if p==0 else 8 if p==2 else 4),'local size',n,p)
        require(code(-u*v,p)*8+code(n*u*h,p) in image,'target',n,p)
        # Sort the cosets by their least element. This is a linear projection
        # for an XOR subspace, since it clears all the leading pivot bits.
        proj = [min(x^z for z in image) for x in range(64)]
        require(all(proj[i^ (1<<j)]==proj[i]^proj[1<<j]
                    for i in range(64) for j in range(6)), 'coset linearity',p)
        for j,z in enumerate(gens):
            c = code(z,p)
            left[j]  = (left[j]<<6) + proj[c*8]
            right[j] = (right[j]<<6) + proj[c]
    # Enumerate all products in each coordinate. The pair is admissible
    # exactly when the lists of local cosets agree at every place.
    def frequencies(cols):
        dist = Counter({0:1})
        for x in cols:
            dist += Counter({k^x:v for k,v in dist.items()})
        require(sum(dist.values())==2**len(cols),'multiplicity')
        return dist
    l,r = map(frequencies,[left,right])
    count = sum(v*r[k] for k,v in l.items())
    require(count in (4,8),'Selmer size', n,count)
    return count, len(S)-1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path, default=Path(__file__).with_name("witnesses.json"))
    parser.add_argument("--upper", type=int, default=1200, help="inclusive end of the interval starting at 1001")
    parser.add_argument("--summary", action="store_true", help="print only totals after full verification")
    args = parser.parse_args()
    if args.upper < 1001:
        parser.error("--upper must be at least 1001")
    if args.path.suffix == ".gz":
        with gzip.open(args.path, "rt", encoding="utf8") as stream:
            rows = json.load(stream)
    else:
        rows = json.loads(args.path.read_text(encoding="utf8"))
    target = [n for n in range(1001, args.upper + 1) if eligible(n)]
    require([e['n'] for e in rows]==target,'interval mismatch')
    hist = Counter()
    for entry in rows:
        size,bad = verify(entry)
        hist[size]+=1
        if not args.summary:
            print(entry['n'],str(entry['a'])+'/'+str(entry['b']),bad,size)
    if args.summary:
        print("Verified interval:", 1001, args.upper)
    print('H3 inputs:',len(rows),'Selmer-size counts:',dict(hist))


if __name__=='__main__':
    main()
