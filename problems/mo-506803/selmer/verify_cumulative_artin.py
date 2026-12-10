"""Check the finite 2-descent and the fixed local Artin calculations for CumulativeArtin.md."""
from fractions import Fraction as Q
from math import gcd
import sys
sys.dont_write_bytecode=True
from verify_fourth_slope import check,code,span,image,leg,prime
from verify_fixed_1019 import basis,orth

P=185233;N=11*P
A=72*N;B=68*N
W=[(-51,3),(P,1),(1,P)]
Sbad=[0,2,3,11,17,P]

def ordinary():
    data={0:[-A],2:[0,-A,5],3:[-A,1-B],11:[0,-A],17:[0,-A],P:[0,-A]}
    gens=[-1,2,3,11,17,P];eq=[];full=[*W,(A*B,A),(-A,A*(A-B))]
    def mask(x):
        b=int(x<0);n=abs(x)
        for j,q in enumerate(gens[1:],1):
            while not n%q:n//=q;b^=1<<j
        check(n==1);return b
    masks=[mask(x)+(mask(y)<<len(gens)) for x,y in full]
    for q,xx in data.items():
        local=span(image(t,A,B,q) for t in xx)
        check(len(local)==(2 if q==0 else 8 if q==2 else 4),"local order",q)
        for x,y in full:check(8*code(x,q)+code(y,q) in local,"membership",q)
        cc=[code(t,q) for t in gens]
        for r in orth(local,6):
            eq.append(sum(((t&r).bit_count()%2)<<j for j,t in enumerate([8*t for t in cc]+cc)))
    check(len(basis(masks))==2*len(gens)-len(basis(eq))==5,"ordinary Selmer")

def cumulative():
    check(prime(P) and N==2037563 and (A,B)==(146704536,138554284))
    check(481**2-3*124**2==P and 403**2+51*296**2==P*25)
    check(gcd(481,124)==gcd(403,296)==1)
    # Affine numerator of f(x,1).
    def num(x): return 3*x**4+32*x*x+108
    for p in (0,2,5,7,17):check(code(Q(3,N),p)==0,"fixed local square",p)
    check(code(Q(num(1),N),3)==0 and 481%3==403%3==1,"ramified quadratic fields at 3")
    for p,s,r1,r2 in [(11,83,5,2),(P,17852924717,135941,183357)]:
        check(num(s)%(p*p)==N%(p*p) and N%p==0 and N%(p*p)!=0,"simple valuation",p)
        check(code(Q(num(s),N),p)==0,"f a local square",p)
        check((r1*r1-3)%p==0 and (r2*r2+51)%p==0 and (3*s-r1-r2)%p==0,"root selection",p)
        v=pow(3,-1,p)
        d1=(481+124*r1)%p;d2=(403+296*r2)%p
        w1=(s*s+6+2*v*r1*s)%p
        w2=(s*s-6+2*v*r2*s)%p
        if p==11:
            check((d1,d2)==(1,5) and (481-124*r1)%p and (403-296*r2)%p)
            check(leg(d1,p)==leg(d2,p)==1)
        else:
            check((d1,d2,w1,w2)==(962,806,182664,182640))
            check((481-124*r1)%p==(403-296*r2)%p==0)
            check(leg(d1*w1,p)==leg(d2*w2,p)==1,"central products")
    print("both cumulative Artin signs +1, using only original local parameters")

def last_pairing():
    for qq,pt,ell in [((-B,-P,P),(0,-1,1),(0,1,1)),((-A,-P,1),(-11,299,-P),(8712,-299,-1))]:
        check(sum(h*x*x for h,x in zip(qq,pt))==0,"tangent point")
        v=[h*x for h,x in zip(qq,pt)];check(tuple(x//gcd(*v) for x in v)==ell)
    check(all(code(P,p)==0 for p in (0,2,3,11,17)))
    u,w=84224,47452
    check((u*u+A//P)%P==0 and (w*w-(B-A)//P)%P==0)
    e1=(u+w)%P;e2=(8712-299*u)%P
    check((e1,e2)==(131676,17424) and leg(e1*e2,P)==-1)
    print("ordinary dimension 5, remaining pairing bit 1, full radical dimension 3")

if __name__=="__main__":
    ordinary();cumulative();last_pairing()
