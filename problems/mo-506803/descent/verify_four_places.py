"""Check the explicit coefficient, the residue-16 classification and the sieve margin."""
from math import isqrt
from fractions import Fraction

def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

def chi(z,p):
    return pow(z%p,(p-1)//2,p)==1

def main():
    n,s,t=5280257,2305,-128
    assert prime(n) and n==s*s-2*t*t and n%24==17
    assert s%128==1 and t%128==0 and s%3==t%3==1
    assert pow(2,(n-1)//4,n)==1
    assert 4**10<3**13
    assert Fraction(400,399)*(4+Fraction(3,4)*Fraction(13,10))==Fraction(1990,399)<5
    rows=0
    for p in range(5,5000):
        if not prime(p) or not chi(2,p): continue
        eps=next(j for j in range(p) if j*j%p==2)
        for e in (eps,-eps):
            root=1+e
            U=root*(root+1);V=root-1;J=U+V
            assert chi(2+e,p)==(p%16 in (1,15))
            assert chi(J*U,p)==chi(2+e,p)
            m1,m2=chi(-1,p),chi(2+e,p)
            for parity in (0,1):
                actual=m1 if m1==m2 else not parity
                expected=(p%16==1) or (p%16 in (9,15) and not parity)
                assert actual==expected,(p,parity)
            rows+=1
    print('example coefficient prime, elementary DHR bound 1990/399 < 5')
    print('residue roots through 4999:',rows)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    main()
