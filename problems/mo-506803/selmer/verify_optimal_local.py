"""Certify the fixed slope attaining the quarter-density local upper bound."""
from fractions import Fraction
from math import gcd, isqrt
from verify_pell_profiles import local_point, square


def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))


def run():
    a,b=-137,120
    P,N=a+b,a-b
    U,V=a*P,b*N
    H=N*N-2*b*b
    K,G=H+4*b*b,4*a*a-H
    assert (P,N,H,K,G)==(-17,-257,193**2,94849,3**4*467)
    assert all(prime(p) for p in (17,257,137,193,94849,467))
    assert U*K-V*G==H*H
    assert pow(V%94849,(94849-1)//2,94849)==1
    assert pow(U%467,(467-1)//2,467)==1
    assert square(Fraction(-G,H),3) and square(Fraction(K,H),3)
    print('square H, both quadratic primes, two unit symbols and the 3-adic pair verified')
    for n in (1,3,5,7):
        A,B=n*U*K,n*V*G
        points=(0,'-A') if n==3 else (0,Fraction(5,4))
        cx,dx=1,1
        for x in points:
            if x=='-A':x=-A
            c,d=local_point(A,B,x,2)
            cx*=c;dx*=d
        assert square(Fraction(cx,-U*V),2) and square(Fraction(dx,n*U*H),2)
        print('odd coefficient at 2, n mod 8 =',n,'target certified')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not use -O.')
    run()
