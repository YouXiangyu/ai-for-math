"""Independent rank certificates for the fixed coefficient family with no prefactor."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from verify_semigroup import local_dimension, local_pair, point_image, reduce_basis, squareclass

Q = 1049
PRIMARY = {2,3,5,7,13,53,113,233,5851}
SECONDARY = {2,3,5,7,11,17,41,2731,6257,9619}


def witnesses(first, n, A):
    both = [0,'-A']
    if first:
        local = {0:['-A'],2:[0,'-A',Fraction(5,4)],3:[0,2],5:[2,4-A],
                 7:both,13:[0,2],53:[0,2],113:[0,5],233:[4,233-A],5851:both}
        if n == Q:
            local.update({3:both,5:[3,1-A],7:[0,5],13:[0,5],53:[0,8],
                          113:[0,12],233:[2,233-A],Q:both})
        return local
    assert n == Q
    return {0:[0],2:[0,'-A',Fraction(5,4)],3:both,5:[0,3],7:both,
            11:both,17:both,41:both,Q:both,2731:[0,3],6257:['-A',6257-A],9619:[0,7]}


def certify(first,n):
    a,b = (39,14) if first else (-63,22)
    U,V = a*(a+b),b*(a-b)
    H = (a-b)**2 - 2*b*b
    K,G = H+4*b*b,4*a*a-H
    A,B = n*U*K,n*V*G
    assert A-B == n*H*H and gcd(a,b)==1
    primes = set(PRIMARY if first else SECONDARY)
    if n==Q: primes.add(Q)
    for p in primes:
        assert all(p%d for d in range(2,isqrt(p)+1))
    for number in (A,B,A-B):
        u=abs(number)
        for p in primes:
            while u%p==0: u//=p
        assert u==1
    roots = [squareclass(t,Q) for t in (U*K,V*G,H*H)]
    assert roots == ([2,2,0] if first else [2,0,0])
    basis_global=[-1,*sorted(primes)]
    rows=[]
    data=witnesses(first,n,A)
    assert set(data)=={0,*primes}
    for p,coordinates in data.items():
        dim=local_dimension(p)
        image=[point_image(x,A,B,p) for x in coordinates]
        assert len(reduce_basis(image))==dim
        target=local_pair(-U*V,n*U*H,p)
        assert len(reduce_basis(image+[target]))==dim
        cols=[squareclass(g,p) for g in basis_global]
        cols += [s<<dim for s in cols]
        for test in range(1,1<<(2*dim)):
            if all(not ((i&test).bit_count()%2) for i in image):
                rows.append(sum(1<<j for j,col in enumerate(cols) if (col&test).bit_count()%2))
    rank=len(reduce_basis(rows)); bits=2*len(basis_global)
    assert bits-rank==3
    print('slope',a,b,'coefficient',n,'bits/rank/dimension',bits,rank,bits-rank)


def graph_checks():
    for r in range(1,6):
        edges=list(combinations(range(r),2)); passing=0
        for mask in range(1<<len(edges)):
            D=[1<<i for i in range(r)]
            for k,(a,b) in enumerate(edges):
                if mask>>k&1:
                    D[a]^=(1<<a)|(1<<b)
                    D[b]^=(1<<a)|(1<<b)
            if len(reduce_basis(D))==r: passing+=1
        print('size',r,'invertible graph counts',passing,1<<len(edges))
        assert passing==[1,2,4,32,448][r-1]


if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not use -O.')
    nonsquares={p for p in PRIMARY if p!=2 and pow(Q,(p-1)//2,p)==p-1}
    assert nonsquares=={3,7}
    certify(True,1)
    certify(True,Q)
    certify(False,Q)
    graph_checks()
