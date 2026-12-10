"""Verify every 2- and 3-adic witness and all 32 sign choices, using integer arithmetic."""
from fractions import Fraction as F
from math import gcd
from itertools import product

def valuation(x,p):
    if not x:raise ValueError("zero")
    e=0
    while x%p==0:
        x//=p;e+=1
    return e,x

def squareclass(t,p):
    t=F(t)
    a,u=valuation(t.numerator,p); b,v=valuation(t.denominator,p)
    if p==2:return ((a-b)%2,(u*pow(v,-1,8))%8)
    return ((a-b)%2,pow(u*pow(v,-1,p)%p,(p-1)//2,p))

def square(t,p):
    return squareclass(t,p)==(0,1)

def hilbert_bit(x,y,p):
    a,u=valuation(x,p);b,v=valuation(y,p)
    if p==2: return (((u-1)//2)*((v-1)//2)+a*((v*v-1)//8)+b*((u*u-1)//8))%2
    return (a*b*((p-1)//2)+a*(pow(v%p,(p-1)//2,p)==p-1)+b*(pow(u%p,(p-1)//2,p)==p-1))%2

def curve(n,t):
    a=t*t+3;b=1-t*t
    g=gcd(a,b);a//=g;b//=g
    P=a+b;N=a-b;U=a*P;V=b*N;H=N*N-2*b*b;K=H+4*b*b;G=4*a*a-H
    A=n*U*K;B=n*V*G
    assert A-B==n*H*H and A*B*(A-B)
    return A,B,-U*V,n*U*H,(H,K,G)

def local_point(A,B,x,p):
    if x==0:return A*B,A
    if x==-A:return -A,A*(A-B)
    assert x!=-B
    assert square(x*(x+A)*(x+B),p), (A,B,x,p)
    return x,x+A

def proof(n,t,p,xs):
    A,B,m,w,_=curve(n,t); u,v=1,1
    for x in xs:
        x=-A if x=='-A' else x
        e,f=local_point(A,B,x,p);u*=e;v*=f
    assert square(F(u,m),p) and square(F(v,w),p),(n,t,p,xs)

def inputs():
    for n in (1,3,5,7):
        for t in (3,7): yield 2,n,t,[0,F(5,4)]
    for t in (0,2):
        yield 2,3,t,['-A']
        yield 2,7,t,['-A',5]
    for n, t, xs in ((1,2,[3]),(1,5,[0]),(2,0,[3]),(2,5,[0]),
                      (3,0,['-A']),(3,5,[0]),(6,2,[0,'-A']),(6,5,[0])):
        yield 3,n,t,xs

def run():
    witness=list(inputs());good={}
    for p,n,t,xs in witness:
        proof(n,t,p,xs);good.setdefault((p,n),[]).append(t)
    classes=0
    for n8,delta,u3 in product((1,3,5,7),(0,1),(1,2)):
        n=next(k for k in range(1,200) if k%8==n8
            and valuation(k,3)[0]==delta and valuation(k,3)[1]%3==u3)
        success={}
        t3_expected = 2 if (delta == 0 and u3 == 1) or (delta == 1 and u3 == 2) else 0
        for t2,t3 in product((3,7),(t3_expected,)):
            assert t2 in good[2,n8] and t3 in good[3,3**delta*u3]
            c2=t2*t2+3;c3=t3*t3+3
            alpha=valuation(c3,3)[0]%2
            ell=valuation(c2,2)[1]*3**alpha
            l=(ell-1)//2%2
            v2=tuple(hilbert_bit(n*c2,z,2) for z in curve(n,t2)[-1])
            v3=tuple(hilbert_bit(n*c3,z,3) for z in curve(n,t3)[-1])
            q=(0,0,(n//3**delta-1)//2%2)
            vec=tuple(a^b^c^d for a,b,c,d in zip(v2,v3,(l,l,0),q))
            if len(set(vec))==1: success.setdefault(vec[0],(t2,t3))
        assert set(success)=={0,1},(n8,delta,u3)
        exceptions = (delta,u3)==(1,1)
        assert success[0]==((3 if exceptions else 7),t3_expected)
        assert success[1]==((7 if exceptions else 3),t3_expected)
        classes+=2
        print(n8,delta,u3,success)
    print(len(witness),'local Kummer proofs,',classes,'profiles passed')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Do not use -O.')
    run()
