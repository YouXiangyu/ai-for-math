"""Check exact sieve constants and exercise the vanishing-block endpoint lemma in both models."""
from fractions import Fraction as Q
from math import prod
import sys
sys.dont_write_bytecode=True
from verify_fourth_slope import check,prime,leg
from verify_split_11p import sqrtmod

def numeric():
    eta=Q(2,10**6);theta=Q(124,125);u=Q(400,399)
    check(4**15<3**19)
    R=Q(1980,399)+4*u*(1/theta-1)
    check(R<Q(4995,1000) and R+Q(1,10**6)<5)
    small=eta*(2*901+4)
    check(small==Q(3612,10**6) and (1+theta)/2+small==Q(999612,10**6)<1)
    check(6**901*100**1603>272**1603)  # e<2.72; margin for summing bands.
    check(20/eta==10000000 and 2*(10000001+100000)+2==20200004)
    print("Richert before tiny errors =",R," lattice exponent =",(1+theta)/2+small)
def run_model(p,forms,ee,B0,J):
    def ev(l,B):return (l[0]*B[0]+l[1]*B[1])%p
    al=[ev(l,B0) for l in forms]
    check(al.count(0)==1 and p>10000)
    idx=al.index(0);check(leg(ee[idx],p)==1,"primitive zero block splits")
    W=next((1,t) for t in range(p) if all(ev(l,(1,t)) for l in forms))
    b=[ev(l,W) for l in forms]
    V1=next((1,t) for t in range(p) if J((1,t))%p and all(ev(l,(1,t)) for l in forms))
    for h in range(p):
        off=(0,h)
        roots=[((b[i]**2-4*al[i]*ev(l,off))*pow((4*al[i]*ev(l,V1))%p,-1,p))%p
               for i,l in enumerate(forms) if al[i]]
        if len(roots)==len(set(roots)):break
    for t in range(p):
        V=(t*V1[0]%p,(h+t*V1[1])%p)
        if J(V)%p==0 or (V[0]*B0[1]-V[1]*B0[0])%p==0:continue
        gam=[ev(l,V) for l in forms]
        D=[(j*j-4*a*g)%p for j,a,g in zip(b,al,gam)]
        if all(leg(q*e,p)==1 for a,q,e in zip(al,D,ee) if a):break
    else:raise ArithmeticError("missing endpoint")
    for a,j,g,q,e in zip(al,b,gam,D,ee):
        if a:
            z=j*pow(2*a,-1,p)%p
            w=sqrtmod(q*pow(e,-1,p),p)*pow(2*a,-1,p)%p
            check((2*a*z-j)%p==0 and (a*(z*z-e*w*w)-g)%p==0 and w!=0)
        else:
            x=g*pow(j,-1,p)%p;y=j
            check(x*y%p==g and j!=0)
    print("p =",p,"zero block =",idx+1,"endpoint =",V,"all block equations checked")
def models():
    p=next(p for p in range(10003,10500,8) if prime(p))
    d=sqrtmod(-2,p)
    n=next(n for n in (1,3,7,11,13,17,19) if leg(n*d,p)==1)
    L=[(1,-1-d),(1,-1+d),(1-d,1),(1+d,1)]
    def psi(B):
        a,b=B;H=a*a-2*a*b-b*b;K=H+4*b*b;G=4*a*a-H
        return a*b*(a+b)*(a-b)*H*K*G
    run_model(p,L,[n*d,-n*d,n*d,-n*d],((1+d)%p,1),psi)
    p=next(p for p in range(10001,10500,4) if prime(p))
    run_model(p,[(1,-c) for c in (3,5,7,11)],[-1]*4,(3,1),
              lambda B:prod(B[0]-r*B[1] for r in range(20)))
if __name__=="__main__":
    numeric();models()
