"""Certified prime congruence families for the simultaneous quadrics.

A bit at q records that p is a nonsquare modulo q. p is a varying odd
prime outside the fixed bad set. Restrict p to 2 mod 3 from the outset.
"""
from selmer import basis, orth, local, factors, dim, pair, sqclass, fibre, slopes, vp
from math import prod, gcd
from fractions import Fraction
from collections import defaultdict
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys, json, time


def constraints(group, cols, target, d):
    checks = list(orth(group,2*d))
    if any((r&target).bit_count()&1 for r in checks):
        return None
    cols = cols+[x<<d for x in cols]
    return tuple(sum(((x&t).bit_count()&1)<<j for j,x in enumerate(cols)) for t in checks)


def nonsquare(p):
    for i in range(2,p):
        if pow(i,(p-1)//2,p)==p-1:
            return i
    raise ValueError(p)


@lru_cache(maxsize=200000)
def support(z):
    z=abs(z)
    return tuple(q for q in factors(z) if vp(z,q)[0]%2)


def solve_slope(a,b,cap=9):
    H = a*a-2*a*b-b*b
    if a*a<=b*b or H<=0 or any(q%4==3 for z in (a+b,a-b,H) for q in support(z)):
        return None
    A,B,c,d,terms=fibre(1,a,b)
    qs=sorted(set().union(*(factors(x) for x in terms))-{2,3})
    if len(qs)>cap:
        return None
    # Include 3 even when it is a good prime, imposing its actual local condition.
    gens=[-1,2,3]+qs
    length=len(gens)+1
    idx={q:i for i,q in enumerate(gens)}

    def mask(z):
        return (int(z<0) | sum(1<<idx[q] for q in support(z)))
    A0,B0,c0,d0 = map(mask,(A,B,c,d))
    blocks=[]
    for q in (0,2,3,*qs):
        L=[]
        for bit,s in enumerate(([1] if not q else [1,3,5,7] if q==2 else
                                [nonsquare(3)] if q==3 else [1,nonsquare(q)])):
            group=local(s*A,s*B,q)
            if group is None:
                # Omit unknown cases. No negative conclusion is drawn.
                continue
            rr=constraints([x[2] for x in group],[sqclass(i,q) for i in gens+[s]],
                           pair(c,s*d,q),dim(q))
            if rr is not None:
                L.append((s if q==2 else bit,rr))
        if not L:
            return None
        blocks.append(L)
    good=defaultdict(list)
    for pattern in product(*blocks):
        p8=pattern[1][0]
        e=int(p8%4==3)
        res=sum(entry[0]<<j for j,entry in enumerate(pattern[3:]))
        # Reciprocity for -1, 2, 3, and each q.
        signs=(e | (int(p8 in (3,5))<<1) | ((1^e)<<2) | (res<<3))
        if e:
            signs ^= sum(1<<idx[q] for q in qs if q%4==3)
        def bit(z):
            return ((z&signs).bit_count()&1)<<1
        # At the varying prime the two rational 2-torsion Kummer classes
        # form a basis by their independent valuation vectors.
        t0=bit(A0^B0) | ((1|bit(A0))<<2)
        t1=(1|bit(1^A0)) | (bit(A0)<<2)
        target=bit(c0) | ((1|bit(d0))<<2)
        rr=constraints((t0,t1),[bit(1<<i) for i in range(length-1)]+[1],target,2)
        if rr is None:
            continue
        eqs=[r for _,rows in pattern for r in rows]+list(rr)
        size=2*length-len(basis(eqs))
        if size<2:
            raise ArithmeticError((a,b,p8,res,size))
        if size<=3:
            good[p8].append(res)
    if good:
        return (a,b,tuple(qs),dict(good))
    return None


def pool(bound, cap=9):
    out=[]
    for a,b in slopes(bound):
        z=solve_slope(a,b,cap)
        if z: out.append(z)
    return out


def lower_bound(rows,common):
    """Condition on common characters, then multiply disjoint event complements.
    The common variables are averaged uniformly with p mod 8. For each setting
    the greedy choice may differ. Any disjoint selection proves a lower bound.
    """
    C={q:i for i,q in enumerate(common)}
    N=1<<len(C)
    byp=defaultdict(list)
    for a,b,qs,good in rows:
        rest=frozenset(set(qs)-set(common))
        pairs=[(j,C[q]) for j,q in enumerate(qs) if q in C]
        mask=sum(1<<i for _,i in pairs)
        for p8, codes in good.items():
            hist=defaultdict(int)
            for x in codes:
                hist[sum(((x>>j)&1)<<i for j,i in pairs)] += 1
            for s,k in hist.items():
                byp[p8].append((Fraction(k,1<<len(rest)),mask,s,rest,a,b))
    B=[]
    for p8 in (1,3,5,7):
        def score(item):
            prob,mask,s,rest,a,b=item
            return (prob/(len(rest)+1),prob,-len(rest))
        lst=sorted(byp[p8],key=score,reverse=True)
        bad=0
        for x in range(N):
            used=set()
            miss=Fraction(1)
            for prob,mask,s,rest,a,b in lst:
                if x&mask == s and used.isdisjoint(rest):
                    used.update(rest)
                    miss*=1-prob
                    if not miss: break
            bad+=miss
        B.append(1-bad/N)
    return B


if __name__=='__main__':
    t=time.monotonic()
    bound=int(sys.argv[1])
    cap=int(sys.argv[2]) if len(sys.argv)>2 else 9
    rows=pool(bound,cap)
    print('slopes',len(rows),'max height',bound,'cap',cap,'time',time.monotonic()-t,flush=True)
    print('k=3',solve_slope(3,1))
    for common in ([5,7,11,13,17,19],[5,7,11,13,17,19,23,29,31]):
        B=lower_bound(rows,common)
        avg=sum(B)/4
        print('conditioned',common,'by p%8',list(map(float,B)),'overall',float(avg),'exact',avg,flush=True)
    print('elapsed',time.monotonic()-t)
