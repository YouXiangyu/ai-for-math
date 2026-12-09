"""Checks for replacement.md. Python 3.10 or later, without -O."""
if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")

from itertools import product,combinations
from math import prod,isqrt

def lmatrix(r,eps,bits):
    L=[[0]*r for _ in range(r)]
    for (i,j),v in zip(combinations(range(r),2),bits):
        L[i][j]=v
        L[j][i]=v^eps
    for i in range(r):
        L[i][i]=sum(L[i])%2
    return L

def rank(A):
    piv={}
    for row in A:
        v=sum(x<<j for j,x in enumerate(row))
        while v:
            b=v.bit_length()
            if b in piv:
                v^=piv[b]
            else:
                piv[b]=v
                break
    return len(piv)

def matrix(e,a,b,c):
    return [[e^a,a^b],[a^c,a]]

def check(L,M):
    r=len(L)
    assert all(sum(row)%2==0 for row in L)
    assert all(sum(col)%2==0 for col in zip(*L))
    block=[[(L[i][j] if u==v else 0) ^ (M[u][v] if i==j else 0)
            for j in range(r) for v in range(2)]
           for i in range(r) for u in range(2)]
    zero_sum=[[1-int(j%2==q) for j in range(2*r)] for q in range(2)]
    extra=2*r-rank(block+zero_sum)
    assert 2*r-rank(block)==2-rank(M)+extra
    return extra

for r in (1,3,5):
    for eps in (0,1):
        for bits in product((0,1),repeat=r*(r-1)//2):
            L=lmatrix(r,eps,bits)
            for a,b,c in product((0,1),repeat=3):
                check(L,matrix(eps,a,b,c))
for r in range(1,36,2):
    for eps,a,b,c in product((0,1),repeat=4):
        M=matrix(eps,a,b,c)
        det=(M[0][0]*M[1][1])^(M[0][1]*M[1][0])
        bits=[1-det if eps==0 else (1 if det else int(j-i<=r//2))
              for i,j in combinations(range(r),2)]
        assert check(lmatrix(r,eps,bits),M)==0

def leg(x,p):
    assert x%p
    return int(pow(x,(p-1)//2,p)!=1)

def get_l(ps):
    for p in ps:
        assert p%24==11 and leg(p,17)
        assert all(p%q for q in range(2,isqrt(p)+1))
    return lmatrix(len(ps),1,[leg(q,p) for p,q in combinations(ps,2)])

base=[11,107,131]
larger=base+[2267,2963,3491,4019]
h=prod(larger[len(base):])
assert h%8==1 and not any(leg(h,q) for q in base+[3,17])
for ps,want in [(base,1),(larger,6)]:
    L=get_l(ps)
    assert rank(L)==want
    print(prod(ps),'L rank',rank(L),'Selmer dimension',3+2*(len(ps)-1-rank(L)))
    for row in L:
        print(''.join(map(str,row)))
print('All checks passed.')
