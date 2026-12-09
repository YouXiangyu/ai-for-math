"""Symbolic 2-descent under the simultaneous prime pattern in SchinzelFibres.md.
Compute the initial dimension and a finite set of auxiliary prime tests.
The program never assumes that the six final polynomial values are actually prime.
"""
if not __debug__:
    raise RuntimeError("Use ordinary Python so all checks are active.")

from math import gcd, prod, isqrt
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"selmer"))
from selmer import basis, orth, factors, sqclass

large=('a','+','-','H','K','g')


def good(p,k):
    H=k*k-2*k-1
    K=k*k-2*k+3
    G=3*k*k+2*k+1
    return (k*(k*k-1)*H*K*G%p and pow(-G*H,(p-1)//2,p)==1
            and pow(K*H,(p-1)//2,p)==1)


def slopes_for(n):
    ps=[p for p in factors(n) if p>7]
    first={p:next(k for k in range(2,p) if good(p,k)) for p in ps}
    yield first


def leg(x,p):
    t=pow(x,(p-1)//2,p)
    if not t: raise ArithmeticError(('zero symbol',x,p))
    return int(t==p-1)


def options(n,ks):
    ps=factors(n)
    n0=n//3 if 3 in ps else n
    j,e=(2,1) if n0%3==1 else ((1,1) if 3 in ps else (1,2))
    b=2**7*3**j*(7 if 7 in ps else 1)
    eps=sum(leg(k*k-2*k-1,p) for p,k in ks.items())%2
    a8=5 if eps else 1
    if j==1:
        a3=(b//3)*(1 if e==2 else -1)%3
    else:a3=1
    ares={3:a3,7:1}
    ares.update({p:k*b%p for p,k in ks.items()})
    small=sorted(set([3,*ps]))
    ids=[-1,2,*small,*large]
    w=len(ids)
    def M(i):return 1<<ids.index(i)
    def dec(v):return tuple(i for i in ids if M(i)&v)
    def encode(x):return sum(M(p) for p in factors(x) if sqclass(x,p)&1)
    N=encode(n)
    V=encode(b)^M('-')
    U=M('a')^M('+')
    A=N^U^M('K')
    B=N^V^M('g')^((e%2)*M(3))
    H=M('H')
    neg=M(-1)
    R=[A^B^(A<<w),(neg^A)^((A^N)<<w),neg^U^V^((N^U^H)<<w)]
    residues8={'a':a8,'+':a8,'-':a8,'H':1,'K':1,'g':1 if e==1 else 3}
    residues8.update({i:i%8 for i in [-1,*small]})
    def rec(i):return (residues8[i]>>1)&1
    def sym2(i):return int(residues8[i] in (3,5))

    # val(p) = 0,1 and symbol of the p-unit part.
    ss={}
    def setleg(i,p,val):
        ss[i,p]=val
        if i not in (-1,2):ss[p,i]=val^(rec(i)&rec(p))
    for p in small+list(large):
        setleg(-1,p,rec(p));setleg(2,p,sym2(p));setleg(p,p,0)
    for p in small:
        for i in small:
            if i!=p:setleg(i,p,leg(i,p))
        a=ares[p]
        nums=[a,a+b,a-b,a*a-2*a*b-b*b,(a-b)**2+2*b*b]
        for i,x in zip(large,nums):setleg(i,p,leg(x,p))
        gv=(n0%3 if p==3 else (3*a*a+2*a*b+b*b)*pow(3**e,-1,p)%p)
        setleg('g',p,leg(gv,p))

    def chi(mask,p):
        return sum(ss[i,p] for i in dec(mask))%2
    bb=encode(b)
    m1,m2,m3=M(-1),M(2),M(3)
    setleg('a','+',chi(m1^bb,'+'))
    setleg('a','-',chi(bb,'-'))
    setleg('+','-',chi(m2^bb,'-'))
    for l,h,k,g in [('a',m1,m3,0),('+',m2,m2^m3,m2),('-',m2^m1,m2,m2^m3)]:
        setleg('H',l,chi(h,l))
        setleg('K',l,chi(k,l))
        setleg('g',l,chi(g^((e%2)*m3),l))
    setleg('K','H',0)
    setleg('g','H',chi((e%2)*m3,'H'))
    setleg('g','K',chi(m2^bb^M('-')^((e%2)*m3),'K'))

    # Each output is an elementary abelian group of pairs of local square classes.
    rows=[neg<<w]
    for p in [2,*small,*large]:
        if p==2:
            fn=lambda i:1 if i==2 else sqclass(residues8[i],2)
            d=3
        else:
            fn=lambda i:int(i==p)|(ss[i,p]<<1)
            d=2
        im=[fn(i) for i in ids]
        ims=im+[x<<d for x in im]
        def loc(x):return xreduce([z for j,z in enumerate(ims) if x>>j&1])
        if p==2:
            gens=[loc(R[0]), loc(R[1]), 7 if n%8==3 else 4]
            if n%8==7:gens.append(5)
        elif p in ps:
            gens=[loc(R[0]),loc(R[1])]
        elif p in ('a','+','K'):
            gens=[2|(2<<2),loc(R[0])]
        elif p=='H':
            assert chi(neg^A,p)==0
            gens=[1<<2,2<<2]
        else:
            assert p in ('-','g',3)
            gens=[2,loc(R[0])]
        if len(basis(gens))!=d:raise ArithmeticError(('local rank',p,gens,n,ks,T))
        for i,x in enumerate(R):
            if len(basis(gens+[loc(x)]))!=d:raise ArithmeticError(('bad distinguished image',p,i,loc(x),gens,n,ks,T))
        for eq in orth(gens,2*d):
            rows.append(sum(1<<i for i,m in enumerate(ims) if (m&eq).bit_count()%2))
    rank=2*w-len(basis(rows))
    extra=[]
    for z in orth(rows,2*w):
        if len(basis(R+extra+[z]))>len(basis(R+extra)):extra.append(z)
    return rank,[(dec(v),dec(v>>w)) for v in extra],ks,eps,b,e,j


def xreduce(vals):
    v=0
    for z in vals:v^=z
    return v



def next_prime_candidates():
    p=5
    while True:
        if all(p%d for d in range(2,isqrt(p)+1)):
            yield p
        p+=2


def constants(n,b,e,entry):
    c,d=entry
    C=prod(p for p in c if isinstance(p,int))
    D=prod(p for p in d if isinstance(p,int))
    x,y,z,s,t=('a' in c,'+' in c,'K' in c,'-' in c,'g' in c)
    w='H' in d
    return (C*D*(-n)**x*(-b)**s*3**(e*t)*(-1)**w,
            C*D*(-n)**y*(-2*b)**s*2**(t+w)*3**(e*t),
            D*n**s*b**(x+y)*2**(y+z+w)*(-1)**w)


def crt(conditions):
    a,mod=0,1
    for residue,m in conditions:
        a+=mod*((residue-a)*pow(mod,-1,m)%m)
        mod*=m
    return a,mod


def prime_plan(n,ks=None):
    if n<=1 or gcd(n,290)!=1 or prod(factors(n))!=n:
        raise ValueError("n must be squarefree, greater than 1 and coprime to 290")
    if ks is None:
        ks=next(slopes_for(n))
    if set(ks)!={p for p in factors(n) if p>7} or not all(good(p,k) for p,k in ks.items()):
        raise ValueError("slopes do not satisfy the required residue conditions")
    rank,extra,ks,eps,b,e,j=options(n,ks)
    tests=[constants(n,b,e,v) for v in extra]
    if len(extra)!=rank-3:raise ArithmeticError("bad quotient dimension")
    controls=[]
    vectors=[]
    for T in next_prime_candidates():
        if len(vectors)==len(extra):break
        if n%T==0:continue
        for k in range(3 if T%4==1 else 1):
            v=sum(leg(row[k],T)<<i for i,row in enumerate(tests))
            if len(basis(vectors+[v]))>len(vectors):
                vectors.append(v)
                controls.append(('a+-'[k],T))
                break
    a3=1 if j==2 else b//3*(1 if e==2 else -1)
    cond=[(5 if eps else 1,8),(a3,27)]
    if n%7==0:cond.append((1,7))
    for p,k in ks.items():
        cond.append((k*b,p))
    for l,T in controls:
        cond.append(({'a':0,'+':-b,'-':b}[l]+T,T*T))
    a,mod=crt(cond)
    if a<=3*b:a+=((3*b-a)//mod+1)*mod
    divisors={l:prod(T for m,T in controls if l==m) for l in 'a+-'}
    answer=dict(n=n,initial=rank,controls=controls,b=b,e=e,a=a,step=mod,
                divisors=divisors,expected=rank-len(controls))
    for h in range(2):
        x=a+h*mod
        polys=(x//divisors['a'],(x+b)//divisors['+'],(x-b)//divisors['-'],
               x*x-2*x*b-b*b,(x-b)**2+2*b*b,(3*x*x+2*x*b+b*b)//(3**e))
        if gcd(prod(polys),mod)!=1:raise ArithmeticError(('fixed prime',answer,polys))
    return answer


if __name__=='__main__':
    import json
    for arg in sys.argv[1:]:
        print(json.dumps(prime_plan(int(arg)),separators=(',',':')))
