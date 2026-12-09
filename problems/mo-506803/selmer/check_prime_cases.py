"""Recheck every claimed prime case. Uses selmer.local only to obtain candidate
abscissae. All group, character, support and rank computations are independent.
Python 3.10+, SymPy. Run normally, without -O, passing the pool JSON path.
"""
if not __debug__:
    raise RuntimeError("Run without -O to keep all exact checks active.")

from pathlib import Path
from math import gcd,prod
from collections import Counter
from functools import lru_cache
import runpy,sys,json,hashlib,time
from sympy import isprime
path=Path(sys.argv[1]).resolve()
raw=path.read_bytes()
print('SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
rows=json.loads(raw)
local=runpy.run_path(str(path.parent/'selmer.py'))['local']
def parity(x):
    return x.bit_count()&1

def rank(vec):
    piv={}
    for v in vec:
        while v:
            mask=v&-v
            if mask in piv:
                v^=piv[mask]
            else:
                piv[mask]=v
                break
    return len(piv)

@lru_cache(500000)
def enc(z,p):
    assert z
    if not p:
        return int(z<0)
    power=0
    while z%p==0:
        power^=1
        z//=p
    if p==2:
        return 4*power+{1:0,7:1,5:2,3:3}[z%8]
    return 2*power+int(pow(z%p,(p-1)//2,p)!=1)

def build(p,s,A,B,c,d,gs):
    aa,bb=s*A,s*B
    shifts=(0,aa,bb)
    dim={0:1,2:3}.get(p,2)
    space={0}
    xs=local(aa,bb,p)
    assert xs
    for x,y,_ in xs:
        assert y>0
        vals=[enc((x+r*y)*y if (x+r*y) else prod(t-r for t in shifts if t!=r),p)
              for r in shifts]
        assert vals[0]^vals[1]^vals[2]==0
        t=vals[0]+(vals[1]<<dim)
        space |= {z^t for z in space}
    assert len(space)==1<<dim
    assert enc(c,p)+(enc(s*d,p)<<dim) in space
    cols=[enc(v,p) for v in gs+[s]]
    cols.extend([v<<dim for v in cols])
    out=[]
    for w in range(1,1<<(2*dim)):
        if all(not parity(w&z) for z in space):
            out.append(sum(parity(w&val)<<i for i,val in enumerate(cols)))
    return out

@lru_cache(None)
def ns(q):
    return next(z for z in range(2,q) if pow(z,(q-1)//2,q)==q-1)
def support(z,gs):
    result=int(z<0)
    z=abs(z)
    for i,p in enumerate(gs[1:],start=1):
        while z%p==0:
            z//=p
            result ^= 1<<i
    assert z==1
    return result
counts=Counter()
start=time.monotonic()
assert len({(a,b) for a,b,*_ in rows})==len(rows)
assert all(q>3 and isprime(q) for q in {q for _,_,qs,_ in rows for q in qs})
for pos,(a,b,qs,g) in enumerate(rows,1):
    assert b>0 and gcd(a,b)==1 and qs==sorted(set(qs))
    assert max(abs(a),b)<=1600 and len(qs)<=10
    H=a*a-2*a*b-b*b
    U,V=a*(a+b),b*(a-b)
    A=U*((a-b)**2+2*b*b)
    B=V*(3*a*a+2*a*b+b*b)
    c,d=-U*V,U*H
    assert A*B!=0 and A-B==H*H!=0
    gs=[-1,2,3]+qs
    h=len(gs)
    width=h+1
    mA,mB,mc,md=[support(z,gs) for z in (A,B,c,d)]
    cache={}
    for tag,words in g.items():
        r=int(tag)
        assert r in (1,3,5,7) and len(words)==len(set(words))
        for word in words:
            assert 0<=word<1<<len(qs)
            val=[(0,1),(2,r),(3,2)]
            val.extend((q,ns(q) if word>>i&1 else 1) for i,q in enumerate(qs))
            eq=[]
            for q,s in val:
                if (q,s) not in cache:
                    cache[q,s]=build(q,s,A,B,c,d,gs)
                eq.extend(cache[q,s])
            # Compute all symbols at the varying prime from QRs.
            zn=next(i for i in range(1,25) if i%3==2 and i%8==r)
            e=int(zn%4==3)
            bits=[e,int((zn*zn-1)//8%2),int(zn%12 not in (1,11))]
            bits.extend(((word>>j)&1) ^ (e*((q-1)//2%2)) for j,q in enumerate(qs))
            mask=sum(bit<<j for j,bit in enumerate(bits))
            lau=parity(mask&mA)
            lab=parity(mask&mB)
            assert parity(mask&mc)==lau^lab and parity(mask&md)==lau
            eq.append(mask + ((e^lau)<<h) + ((lau^lab)<<(h+width)))
            eq.append((mask<<width)+(lau<<h)+(lau<<(h+width)))
            sd=2*width-rank(eq)
            assert sd in (2,3),(a,b,r,word,sd)
            counts[sd]+=1
    if pos%2000==0:print(pos,counts,round(time.monotonic()-start,2),flush=True)
print('verified',len(rows),counts,round(time.monotonic()-start,2))
