"""Check the larger-curve descending certificate and fixed bipartite prime classes."""
from math import gcd,prod
import sys
sys.dont_write_bytecode=True
from verify_fourth_slope import check,code,span,image,prime,leg
from verify_fixed_1019 import basis,orth

def root(a,p):
    """Tonelli--Shanks for a residue at an odd prime, with final identity check."""
    a%=p
    check(leg(a,p)==1)
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    z=next(z for z in range(2,p) if leg(z,p)==-1)
    m=s;c=pow(z,d,p);t=pow(a,d,p);r=pow(a,(d+1)//2,p)
    while t!=1:
        i=1;u=t*t%p
        while u!=1:
            u=u*u%p;i+=1
        check(i<m)
        b=pow(c,1<<(m-i-1),p)
        r=r*b%p;t=t*b*b%p;c=b*b%p;m=i
    check(r*r%p==a)
    return r

def pclass(p):
    check(prime(p) and p%8==1)
    check([leg(p,q) for q in (3,11,17,107,827)]==[1,1,1,1,-1])
    signs=[]
    for h,j,u,v,w in [(-187,1177,55,3,2),(33,1177,275,3,8),(-20009,33,88,1,29)]:
        a=root(h,p)
        check((u*u-h*v*v)==j*w*w and leg(j,p)==1)
        S1,S2=leg(u+v*a,p),leg(u-v*a,p)
        check(S1==S2 and S1!=0)
        signs.append(S1)
    return tuple(signs)

def main():
    N=1282283;m=3817356491;p,q=13,229
    check(N==479*2677 and m==N*p*q and all(prime(k) for k in [479,2677,p,q]))
    u,v=8,109
    coords=[abs(u*u+2*u*v-6*v*v)//2,abs(u*u-2*u*v-6*v*v)//2,u*u+6*v*v]
    check(coords==[34739,36483,71350])
    check(sum(x**4 for x in coords)==2*m*m and gcd(*coords)==1,"larger point")
    check((coords[2])**2==(coords[0]+coords[1])**2+6*(coords[0]-coords[1])**2)
    check(4*m==3*(coords[0]+coords[1])**2+17*(coords[0]-coords[1])**2)
    check(all(code(p,s)==code(q,s) for s in (0,2,3,17,479,2677)))
    check([leg(k*N,p) for k in [72,68,4]]==[1,-1,-1] and leg(-1,p)==1)
    check([leg(k,p) for k in [-51,3]]==[1,1])
    A,B=72*m,68*m
    L={0:[-A],2:[0,-A,5],3:[-A,3],13:[0,-A],17:[0,-A],
       229:[0,-A],479:[0,-A],2677:[0,-A]}
    S=[-1,*sorted(set(L)-{0})]
    rows=[]
    for s,points in L.items():
        local=span(image(x,A,B,s) for x in points)
        check(len(local)==(8 if s==2 else 2 if s==0 else 4),"local image order",s)
        check(8*code(-51,s)+code(3,s) in local,"target",s)
        v=[code(k,s) for k in S]
        for z in orth(local,6):
            rows.append(sum(((z&t).bit_count()&1)<<i for i,t in enumerate([8*j for j in v]+v)))
    check(2*len(S)-len(basis(rows))==3,"larger ordinary dimension")
    print("larger coefficient 3817356491: primitive point, all local images and Selmer dimension 3")
    print("13 and 229: equal old square classes, invertible exchange matrix; descend to 1282283")

    for p in (58897,95929,143617):check(pclass(p)==(1,1,1),"first class",p)
    for p in (18913,20353,23017):check(pclass(p)==(1,1,-1),"second class",p)
    print("bipartite example: three primes in each explicitly checked class")
    check(973379*58897*18913==1084265324339219)

if __name__=="__main__":main()
