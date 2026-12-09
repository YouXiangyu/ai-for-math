"""Exact finite checks for composite.md. Use Python 3.10+ without -O."""
if not __debug__:
    raise RuntimeError("Run without -O to keep all exact checks active.")

from itertools import product, combinations
from math import prod, isqrt
def sc(q,p):
    assert q
    if not p:
        return int(q<0)
    v=0
    while q%p==0:
        q//=p
        v^=1
    if p==2:
        return v+{1:0,7:2,5:4,3:6}[q%8]
    return v+2*int(pow(q,(p-1)//2,p)!=1)

def loc(P,p,A=792,B=748):
    roots=0,-A,-B
    u,v,w=[sc(P-r if P!=r else prod(P-s for s in roots if s!=r),p) for r in roots]
    assert u^v^w==0
    return (u,v)

def image(wit,p,A=792,B=748):
    spans={(0,0)}
    for x in wit:
        y,z=loc(x,p,A,B)
        spans|={(a^y,b^z) for a,b in spans}
    assert len(spans)==(2 if p==0 else 8 if p==2 else 4)
    return spans

witnesses={0:[-792],2:[0,-792,5],3:[-792,3],11:[0,-792],17:[0,-792]}
spaces={p:image(X,p) for p,X in witnesses.items()}
for p,X in witnesses.items():
    print(p, [loc(x,p) for x in X], (sc(-6,p),sc(66,p)), 'generators',[sc(q,p) for q in [-1,2,3,11,17]])
reps=[s*prod(xx) for s in (1,-1) for k in range(5) for xx in combinations([2,3,11,17],k)]
out=[(a,b) for a,b in product(reps,repeat=2) if all((sc(a,p),sc(b,p)) in L for p,L in spaces.items())]
print('base',out)
assert len(out)==8 and (-6,66) in out

def rank(rows):
    rows=list(rows)
    total=0
    while any(rows):
        h=max(rows).bit_length()-1
        p=next(x for x in rows if x>>h)
        rows=[x^p if x>>h else x for x in rows]
        total+=1
    return total

def rows_of_laplacian(bits,r):
    L=[0]*r
    for ok,(i,j) in zip(bits,combinations(range(r),2)):
        if ok:
            L[i]^=(1<<i)|(1<<j)
        else:
            L[j]^=(1<<i)|(1<<j)
    return L

def cyclic(r):
    assert r>0 and r%2==1
    return rows_of_laplacian([j-i<=r//2 for i,j in combinations(range(r),2)],r)

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def allowed(p):
    return p%24==11 and prime(p) and pow(p,8,17)==16

def chi(a,p):
    assert a%p
    return int(pow(a,(p-1)//2,p)==p-1)

def choose(L):
    ps=[]
    p=11
    for j in range(len(L)):
        while not (allowed(p) and all(chi(p,q)==(L[i]>>j)&1 for i,q in enumerate(ps))):
            p+=24
        ps.append(p)
        p+=24
    return ps

def check_laws(L):
    r=len(L)
    for i in range(r):
        assert L[i].bit_count()%2==0
        assert sum((z>>i)&1 for z in L)%2==0
        for j in range(i):
            assert ((L[i]>>j)^(L[j]>>i))&1==1
    I=[1<<i for i in range(r)]
    # Rank on the two sets of r variables after imposing zero parity.
    rows=[*L,*[I[i]|((L[i]^I[i])<<r) for i in range(r)],(1<<r)-1,((1<<r)-1)<<r]
    assert 2*r-rank(rows)==2*(r-1-rank(L))

def exact_dimension(ps):
    n=prod(ps)
    assert n%11==0
    A,B=72*n,68*n
    gens=[-1,2,3,17,*ps]
    constraints=[]
    for p in [0,2,3,17,*ps]:
        xs=[q*(n//11) for q in witnesses[p]] if p in (0,2,3,17) else [0,-A]
        L=image(xs,p,A,B)
        assert (sc(-6,p),sc(6*n,p)) in L
        d={0:1,2:3}.get(p,2)
        vals=[sc(q,p) for q in gens]
        cols=vals+[v<<d for v in vals]
        for v in range(1,1<<(2*d)):
            if all((v&(l|(rr<<d))).bit_count()%2==0 for l,rr in L):
                constraints.append(sum(((v&c).bit_count()%2)<<j for j,c in enumerate(cols)))
    return 2*len(gens)-rank(constraints)

for r in [1,3,5]:
    for bits in product((0,1),repeat=r*(r-1)//2):
        check_laws(rows_of_laplacian(bits,r))

for r in range(1,102,2):
    M=cyclic(r)
    assert rank(M)==r-1
    check_laws(M)

for r in (1,3,5,7,9,11):
    for typ in ['cyclic','transitive']:
        M=cyclic(r) if typ=='cyclic' else rows_of_laplacian([1]*(r*(r-1)//2),r)
        ps=choose(M)
        for i,p in enumerate(ps):
            for j,q in enumerate(ps):
                if i!=j:
                    assert chi(q,p)==(M[i]>>j)&1
        d=exact_dimension(ps)
        assert d==3+2*(r-1-rank(M))
        print(typ,r,ps,prod(ps),d)
print('All checks passed.')
