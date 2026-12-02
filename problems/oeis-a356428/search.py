"""Search two interleaving prime tuples giving a long greatest-prime-factor trajectory."""
import argparse
from bisect import bisect_right
from fractions import Fraction
from functools import reduce
import json
from math import gcd, isqrt, lcm
from pathlib import Path
from sympy import isprime, primerange


def parity_slopes(length):
    raw = [Fraction(1), Fraction(1)]
    for j in range(1, length):
        raw.append(raw[j - 1] * Fraction(length + 1 - j, length - j))
    out = []
    for values in (raw[::2], raw[1::2]):
        scale = lcm(*(x.denominator for x in values))
        v = [int(x * scale) for x in values]
        h = reduce(gcd, v)
        out.append([n // h for n in v])
    return out


def prime_parameters(slopes, first, last, bases, size=1_000_000):
    rules=[]
    for q in bases:
        residues = {(-pow(a, -1, q)) % q for a in slopes if a % q}
        rules.extend((q, r) for r in residues)
    for lo in range(first, last + 1, size):
        hi = min(last, lo + size - 1)
        flags = bytearray([1]) * (hi - lo + 1)
        for q, r in rules:
            start = (r - lo) % q
            if start < len(flags):
                flags[start::q] = bytes((len(flags) - 1 - start) // q + 1)
        for j, keep in enumerate(flags):
            if keep:
                t = lo + j
                if all(isprime(1 + a*t) for a in slopes):
                    yield t


def find(length, e_start, e_end):
    even, odd = parity_slopes(length)
    a, b = even[0], odd[0]
    o_start = max(1, a*e_start // b)
    o_end = length*a*e_end // ((length-1)*b) + 1
    sievelimit = min(20_000, max(2, min(1+min(even)*e_start, 1+min(odd)*o_start)-1))
    bases=list(primerange(2,sievelimit+1))
    ts0=list(prime_parameters(even,e_start,e_end,bases))
    ts1=list(prime_parameters(odd,o_start,o_end,bases))
    print('parameter counts', length, (e_start,e_end), len(ts0),len(ts1), flush=True)
    for x in ts0:
        low = (a*x)//b
        j=bisect_right(ts1,low)
        if j == len(ts1): continue
        y=ts1[j]
        if (length-1)*b*y >= length*a*x: continue
        ps=[1+(odd[i//2]*y if i%2 else even[i//2]*x) for i in range(length+1)]
        if not (length < ps[0] and all(p<q for p,q in zip(ps,ps[1:]))):continue
        states=[(length+1-j)*ps[j-1]*ps[j] for j in range(1,length+1)]
        assert all(n-p==m for n,p,m in zip(states,ps[1:],states[1:]))
        return dict(length=length, parity_parameters=[x,y],even_slopes=even,odd_slopes=odd,
                    primes=ps,states=states,start=states[0])


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('length',type=int);ap.add_argument('start',type=int);ap.add_argument('end',type=int);ap.add_argument('--out',type=Path);args=ap.parse_args();r=find(args.length,args.start,args.end)
    if r:
        print(json.dumps(r));
        if args.out:args.out.write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
