"""Exact Cassels pairing on one fixed n=1019 fibre. No search for global points."""
from fractions import Fraction
from itertools import product
from math import gcd,prod
import sys

sys.dont_write_bytecode = True
from verify_fourth_slope import check, code, span, image, code_mask

n,a,b=1019,-49,24
U,V=a*(a+b),b*(a-b)
H=a*a-2*a*b-b*b
K,G=H+4*b*b,4*a*a-H
A,B=n*U*K,n*V*G
classes=[(-67,4177,-279859),(73,4177,304921),(6481,6481,1)]
qs=[2,3,5,7,67,73,1019,4177,6481]
tangents=[[(2,-2993,347),(-4,-161073,2601),(319,3456215,74060)],
          [(1,-9714,-1111),(-1,-14297,-131),(-44,933989,-137823)]]


def vp(t,p):
    t=Fraction(t)
    check(t!=0)
    a,b=t.numerator,t.denominator
    k=0
    while a%p==0:a//=p;k+=1
    while b%p==0:b//=p;k-=1
    return k,Fraction(a,b)


def ratmod(x,m):
    x=Fraction(x)
    return ((x.numerator%m)*pow(x.denominator,-1,m))%m


def unitroot(v,p,k):
    """Find a unit root with three extra digits before taking its working residue."""
    m=p**(k+3);a=ratmod(v,m)
    if p==2:
        check(a%8==1)
        r=1
        for e in range(3,k+3):
            if (r*r-a)%(2**(e+1)):
                r+=2**(e-1)
    else:
        r=next(j for j in range(1,p) if (j*j-a)%p==0)
        e=1
        while e<k+3:
            e=min(2*e,k+3)
            mod=p**e
            r=(r-(r*r-a)*pow(2*r,-1,mod))%mod
    check((r*r-a)%m==0,"unit square lift",p,r,v)
    return r%(p**k)


def trial_values(p):
    roots=(0,-A,-B)
    yield from roots
    for u in range(1,18,2):
        yield Fraction(u,p*p)
    for j in range(max(vp(z,p)[0] for z in (A,B,A-B))+4):
        for root in roots:
            for u in range(1,min(100,p*4)):
                yield root+u*p**j


def forms(i):
    c,d,e=classes[i]
    coeffs=[(-(A-B),d,-e),(-B,-c,e),(-A,-c,d)]
    lines=[]
    for coeff, point in zip(coeffs,tangents[i]):
        check(sum(k*t*t for k,t in zip(coeff,point))==0,"tangent point",i)
        L=[k*t for k,t in zip(coeff,point)]
        g=gcd(*L)
        lines.append(tuple(z//g for z in L))
    return lines


def hilb(a,b,p):
    x,y=code(a,p),code(b,p)
    if p==2:
        return ((x>>1&y>>1)^(x>>2&y)^(y>>2&x))&1
    return ((x>>1&y)^(y>>1&x)^((p>>1)&(x>>1)&(y>>1)))&1


def local_witness(i,p):
    c=classes[i]
    lines=forms(i)
    for x in trial_values(p):
        roots=[Fraction(z,d) for z,d in zip((x,x+A,x+B),c)]
        if any(q and code(q,p)!=0 for q in roots):
            continue
        parts=[None if z==0 else vp(z,p) for z in roots]
        scale=max([0]+[-u[0]//2 for u in parts if u is not None])
        for k in [7 if p!=2 else 13, 12 if p!=2 else 19]:
            mod=p**k
            us=[0 if u is None else p**(scale+u[0]//2)*unitroot(u[1],p,k)
                for u in parts]
            for signs in product([1,-1],repeat=3):
                v=[(j*s)%mod for j,s in zip(us,signs)]
                t=p**scale
                triples=[(t,v[1],v[2]),(t,v[0],v[2]),(t,v[0],v[1])]
                evals=[sum(a*b for a,b in zip(L,V))%mod for L,V in zip(lines,triples)]
                if all(z!=0 and vp(z,p)[0]<k-(3 if p==2 else 0) for z in evals):
                    return x,scale,k,v,evals
    raise ArithmeticError(("no local witness",i,p))


def run():
    for i in (0,1):
        signs={j:[] for j in range(i+1,3)}
        print("class",i+1,"primitive tangent forms",forms(i))
        for p in qs:
            need=[j for j in signs if any(code(d,p) for d in classes[j])]
            if not need:
                continue
            x,scale,k,v,L=local_witness(i,p)
            loc={j+1:sum(hilb(e,d,p) for e,d in zip(L,classes[j]))%2 for j in need}
            for j in need:signs[j].append(loc[j+1])
            print("place",p,"T affine X",str(x),"scale",scale,"bits",loc)
        for j,z in signs.items():
            check(all(d>0 for d in classes[j]), "real Hilbert symbols")
            print("pair",i+1,j+1,"total",sum(z)%2)


if __name__=="__main__":
    run()
