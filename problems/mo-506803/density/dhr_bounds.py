"""Rigorous outward rounding for the weighted sieve bounds in dimensions two through six.

No numerical library and no floating-point comparisons. The DHR cutoffs
use the enclosures in Booker--Browning's supplementary table (kappa=2, 3, 4, 5, 6).
"""
from fractions import Fraction as F
from math import factorial
import sys

S = 10**42
CASES = {
    2: ('5.35772744559446184227','4.26645028414864191641',1300,37,6,F(3,2),F(3,2),8),
    6: ('18.06790025457946126576','14.01464492084182389036',2650,696,9,F(11,2),F(1,2),24),
    3: ('8.37193124087477434281','6.64085945080065843931',1860,197,8,F(11,4),F(9,4),13),
    4: ('11.53179905439832462731','9.07224868172113415960',2160,361,9,F(4),F(2),18),
    5: ('14.77356088630710488056','11.53470972312165202890',2370,538,9,F(5),F(1),22),
}


def ceildiv(a,b):
    return -((-a)//b)


def floor(x):
    return x.numerator//x.denominator


def ceil(x):
    return -floor(-x)


def expbd(x):
    # First 161 terms and a geometric majorant for the tail.
    term=total=F(1)
    for j in range(1,161):
        term=term*x/j
        total+=term
    if not 0<x<161:
        raise ArithmeticError('exp input')
    return total,total+term*x/(161-x)


def constant(K):
    n=512
    H=sum(F(1,i) for i in range(1,n+1))
    lo=F(floor(S*K*(H-F(1,2*n))),S)
    hi=F(ceil(S*K*(H-F(1,2*(n+1)))),S)
    A=F(n**K,2**K*factorial(K))
    return floor(S*A/expbd(hi)[1]),ceil(S*A/expbd(lo)[0])


def cutoff(x,D):
    v=F(x)
    l=floor(D*v)
    if l!=floor(D*(v+F(1,10**20))):
        raise ArithmeticError('cutoff cell')
    return l


def check(D,K):
    if D%100:raise ValueError('use a multiple of 100')
    ALPHA,BETA,vv,ww,h,marked,omit,goal=CASES[K]
    v,w=F(vv,100),F(ww,100)
    u=v/(v-w)
    V,W=int(v*D),int(w*D)
    ac,bc=cutoff(ALPHA,D),cutoff(BETA,D)
    c0,c1=constant(K)
    sk=D**K
    low=[0]*(V+1)
    high=[0]*(V+1)
    for i in range(1,2*D+1):
        low[i]=c0*i**K//sk
        high[i]=ceildiv(c1*i**K,sk)
    for i in range(2*D+1,ac+1):
        a=i**K; b=(i-1)**K
        low[i]=(a*low[i-1]-(a-b)*high[i-2*D])//b
        high[i]=ceildiv(a*high[i-1]-(a-b)*low[i-2*D-1],b)
    for i in range(1,ac+1):
        x,y=low[i],high[i]
        if x<=0 or x>y:raise ArithmeticError(('sigma',i))
        low[i]=S*S//y
        high[i]=ceildiv(S*S,x)
    f0=[0]*(V+1)
    f1=[0]*(V+1)
    for i in range(bc+1,V+1):
        a=i**K; b=(i-1)**K
        if i>bc+1:
            f0[i]=max(f0[i-1],(b*f0[i-1]+(a-b)*low[i-D])//a)
        f1[i]=min(S,ceildiv(b*f1[i-1]+(a-b)*high[i-D-1],a))
        if i==ac+1:
            low[i]=max(S, b*low[i-1]//a)
            high[i]=high[i-1]
        elif i>ac+1:
            low[i]=max(S,(b*low[i-1]+(a-b)*f0[i-D-1])//a)
            high[i]=min(high[i-1],ceildiv(b*high[i-1]+(a-b)*f1[i-D],a))
        if not (0<=f0[i]<=f1[i]<=S and S<=low[i]<=high[i]):
            raise ArithmeticError(('sieve',i))
    # Integral of decreasing F against increasing non-negative weight.
    def upper(i):
        # Selberg upper sieve for true dimension at most 3/2, on s<=2.
        if K==2 and i<2*D:
            return min(high[i],ceildiv(13*S*D**2,i*i))
        return high[i]
    I=sum(ceildiv(upper(i)*(i+1-W),(V-i-1)*(V-W)) for i in range(W,V-D))
    no_credit=h*u+marked*F(I,f0[V])
    # Integrate over the inner subinterval starting beyond beta and
    # ending at v-1/D. The endpoints avoid any need for uniformity at zero.
    rebate=omit*u*F(sum(f0[bc+2:V-1]),V*f1[V])
    bound=no_credit-rebate
    # Present decimal enclosures, not rounded floating point values.
    def dn(t):
        return floor(t*10**7)
    def up(t):
        return ceil(t*10**7)
    print('dimension',K,'mesh',D,'units 1e-7')
    print('f(v) >=',dn(F(f0[V],S)))
    print('integral <=',up(F(I,S)),'ordinary bound <=',up(no_credit),
          'rebate >=',dn(rebate),'net <=',up(bound))
    if bound>=goal:raise ArithmeticError(('insufficient enclosure',K))


if __name__=='__main__':
    for kk in (2,3,4,5,6):
        check(int(sys.argv[1]) if len(sys.argv)>1 else (50000 if kk in (3,6) else 10000), kk)
