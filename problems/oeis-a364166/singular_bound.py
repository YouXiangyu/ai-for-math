"""Exact rational bound for the odd-prime part of the Goldbach singular factor.

For consecutive k,k+1,k+2 the two terms not divisible by 3 have disjoint
sets of odd prime factors >=5 (their difference is 1 or 2). If k+2<=X,
the product of the union is <=X^2. Among sets of exactly r distinct primes
>=5, the first r primes minimize the product of the primes and maximize
product((p-1)/(p-2)) because each factor decreases strictly with p.
"""
from fractions import Fraction
from math import isqrt

def next_prime(n):
    n+=1
    while any(n%d==0 for d in range(2,isqrt(n)+1)):
        n+=1
    return n

for e,percent in [(9,9), (18,6), (24,4), (36,2), (48,1)]:
    X=10**e
    prod=1
    s=Fraction(1)
    p=5
    count=0
    while prod*p<=X*X:
        prod*=p
        s*=Fraction(p-1,p-2)
        count+=1
        p=next_prime(p)
    # The multiple of 3 has singular factor >=2. The others' product <=s.
    # Therefore max/min >= 2/sqrt(s). If all three exact counts equal g
    # while (1-epsilon)*C*S(j)<=g<=(1+epsilon)*C*S(j), then max/min
    # would be at most (1+epsilon)/(1-epsilon) for any common C>0.
    eps=Fraction(percent,100)
    assert 4*(1-eps)**2 > s*(1+eps)**2
    print('X=10^%d count=%d next=%d product=%d bound=%s relative_error_strictly_exceeds=%d%%' % (e,count,p,prod,s,percent))
