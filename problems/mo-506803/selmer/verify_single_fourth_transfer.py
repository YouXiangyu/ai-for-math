"""Recheck the fixed N=2037563 fourth-descent deletion, using only exact arithmetic."""
from math import gcd,prod
from verify_fourth_slope import check,code,span,image,leg,prime
from verify_fixed_1019 import basis,orth

def main():
    P=185233;p,q=13,373;N=11*P;m=N*p*q
    check(all(prime(r) for r in (p,q,11,P)) and N==2037563 and m==9880142987)
    s,t=152,125
    a,b,c=abs(s*s+2*s*t-6*t*t)//2,abs(s*s-2*s*t-6*t*t)//2,s*s+6*t*t
    check((a,b,c)==(16323,54323,116854))
    check(a**4+b**4+c**4==2*m*m and (a+b)**2+6*(a-b)**2==c*c
          and 3*(a+b)**2+17*(a-b)**2==4*m,"explicit lifted covering")
    old_places=[0,2,3,11,17,P]
    check(all(code(p,s)==code(q,s) for s in old_places),"matching local classes")
    check(p%8==q%8==5 and [leg(p,s) for s in old_places[2:]]==[1,-1,1,1])
    check([leg(k*N,p) for k in (72,68,4)]==[1,-1,-1] and leg(-1,p)==1,"invertible M")
    A,B=72*m,68*m
    check((A,B)==(711370295064,671849723116))
    roots=[(A*B,A),(-A,A*(A-B))]
    W=[(-51,3),(P,1),(1,P)]
    for r in (p,q):check(all(code(x,r)==code(y,r)==0 for x,y in W))
    places={0:[-A],2:[0,-A,5],3:[-A,3],11:[0,-A],13:[0,-A],17:[0,-A],373:[0,-A],P:[0,-A]}
    gens=[-1,*sorted(set(places)-{0})]
    eq=[];bits=[]
    for c,d in [*W,*roots]:
        def mask(z):
            res=0
            if z<0:res+=1;z=-z
            for i,r in enumerate(gens[1:],1):
                while z%r==0:
                    z//=r;res^=1<<i
            check(z==1,"unsupported class")
            return res
        bits.append(mask(c)+(mask(d)<<len(gens)))
    for r,xx in places.items():
        loc=span(image(x,A,B,r) for x in xx)
        check(len(loc)==(2 if r==0 else 8 if r==2 else 4),"local generation",r)
        check(all(8*code(c,r)+code(d,r) in loc for c,d in W),"local classes",r)
        xs=[code(s,r) for s in gens]; cols=[8*x for x in xs]+xs
        for row in orth(loc,6):
            eq.append(sum(((a&row).bit_count()%2)<<j for j,a in enumerate(cols)))
    check(len(basis(bits))==2*len(gens)-len(basis(eq))==5,"full ordinary Selmer")
    for Q,point,L in [((-B,-P,P),(0,-1,1),(0,1,1)),
                      ((-A,-P,1),(-36,-47027,-36490901),(138254688,47027,-197))]:
        check(sum(c*t*t for c,t in zip(Q,point))==0,"rational tangent point")
        h=[c*t for c,t in zip(Q,point)]
        check(tuple(x//gcd(*h) for x in h)==L,"primitive tangent")
    for r in (0,2,3,11,13,17,373):check(code(P,r)==0,"other bad Hilbert symbols",r)
    u,w=117037,84281
    check((u*u+A//P)%P==0 and (w*w-(B-A)//P)%P==0,"Hensel")
    l2=(u+w)%P;l3=(138254688+47027*u)%P
    check((l2,l3)==(16085,141740) and leg(l2*l3,P)==1,"larger beta-gamma")
    cases=[
        (3,P,481,124,1,(4,131),(-1,-1)),
        (-51,P,403,296,5,(1,180),(1,1)),
        (P,P,P,137,408,(3,15),(1,-1))
    ]
    changes=[]
    for h,j,u,v,w,rt,sign in cases:
        check(u*u-h*v*v==j*w*w and gcd(u,v)==1,"governing norm")
        ss=[]
        for rr,x in zip((p,q),rt):
            check((x*x-h)%rr==0 and leg(j,rr)==1)
            check(leg(u+v*x,rr)==leg(u-v*x,rr),"root independence")
            ss.append(leg(u+v*x,rr))
        check(tuple(ss)==sign,"Frobenius signs")
        changes.append(int(ss[0]!=ss[1]))
    check(changes==[0,0,1],"smaller pairing")
    print("m=9880142987: explicit quartic and covering point, full ordinary dimension 5")
    print("reference Cassels form zero on the normalized space")
    print("deletion 13 and 373: normalized Cassels changes (0,0,1)")
    print("N=2037563: ordinary dimension 5; full radical dimension 3 with target in radical")

if __name__=="__main__":main()
