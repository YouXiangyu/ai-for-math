"""Verify the base Selmer space, governing identities and prime tests in SplitElevenPrime.md."""
from itertools import combinations
import sys
sys.dont_write_bytecode=True
from verify_fourth_slope import check,code,span,image,leg,prime,code_mask
from verify_fixed_1019 import basis

GEN=[-1,2,3,11,17]
W=[(-51,3),(-22,2),(34,22)]
def mask(x):
    return next(i for i in range(32) if code_mask(i,GEN)==x)
def tensor(v,w):
    a,b=map(mask,v);c,d=map(mask,w)
    return sum((( (a>>i&1)*(d>>j&1) ^ (b>>i&1)*(c>>j&1) )<< (5*i+j)) for i in range(5) for j in range(5))
def sym(t):
    return sum((t>>(5*i+j)&1 ^ t>>(5*j+i)&1)<<(5*i+j) for i in range(5) for j in range(i))
def check_old():
    A,B=72*11,68*11
    data={0:[-A],2:[0,-A,5],3:[-A,-750],11:[0,-A],17:[0,-A]}
    loc={p:span(image(x,A,B,p) for x in xs) for p,xs in data.items()}
    for p,sub in loc.items():check(len(sub)==(2 if p==0 else 8 if p==2 else 4),"local image",p)
    vals=[code_mask(i,GEN) for i in range(32)]
    got={i+(j<<5) for i,x in enumerate(vals) for j,y in enumerate(vals)
         if all(8*code(x,p)+code(y,p) in sub for p,sub in loc.items())}
    check(got==span(mask(a)+(mask(b)<<5) for a,b in W) and len(got)==8,"base Selmer")
    ts=[tensor(v,w) for v,w in combinations(W,2)]
    check(len(basis([sym(t) for t in ts]))==3,"independent commutator evaluations")
    def raw(a,b):
        a=mask(a);b=mask(b)
        return sum(((a>>i&1)*(b>>j&1))<<(5*i+j) for i in range(5) for j in range(5))
    check(ts[0]==raw(-17,2)^raw(3,-11))
    check(ts[1]==raw(-51,51)^raw(3,33)^raw(-17,1122))
    check(ts[2]==raw(-22,22)^raw(2,34))
    # x^2-h*y^2=j*w^2 for the displayed radicals x+y sqrt(h).
    for h,j,x,y,w in [(-17,2,1,1,3),(3,-11,1,2,1),(-51,51,0,1,1),(3,33,6,1,1),
                         (-17,1122,17,7,1),(-22,22,0,1,1),(2,34,6,1,1)]:
        check(x*x-h*y*y==j*w*w,"norm identity",h,j)
def sqrtmod(a,p):
    a%=p
    check(leg(a,p)==1,"required a square",a,p)
    s=0;q=p-1
    while q%2==0:q//=2;s+=1
    z=2
    while leg(z,p)!=-1:z+=1
    m=s;c=pow(z,q,p);t=pow(a,q,p);r=pow(a,(q+1)//2,p)
    while t!=1:
        i=1
        while pow(t,1<<i,p)!=1:i+=1
        check(i<m,"Tonelli index")
        b=pow(c,1<<(m-i-1),p);r=r*b%p;t=t*b*b%p;c=b*b%p;m=i
    check(r*r%p==a);return r
def inside(p):
    return prime(p) and p%8==1 and all(leg(p,q)==1 for q in (3,11,17))
def signs(p):
    check(inside(p),"outside the required prime progression",p)
    terms=[]
    for rad in [[(-17,1,1),(3,1,2)],[(-51,0,1),(3,6,1),(-17,17,7)],[(-22,0,1),(2,6,1)]]:
        sign=1
        for h,u,v in rad:
            r=sqrtmod(h,p);s=leg(u+v*r,p)
            check(s==leg(u-v*r,p) and s!=0,"root choice",h,p)
            sign*=s
        terms.append(sign)
    return tuple(terms)
if __name__=="__main__":
    check_old()
    cases={}
    for q in range(17,100000,8):
        if inside(q):cases.setdefault(signs(q),q)
        if len(cases)==8:break
    check(len(cases)==8 and cases[(1,1,-1)]==5449)
    check(signs(185233)==(1,1,-1))
    print("Old Selmer dimension 3; radicals give all three cup tensors, with independent commutators.")
    print("Least prime in each sign class:",sorted((p,s) for s,p in cases.items()))
    for x in sys.argv[1:]:
        p=int(x)
        if inside(p):print("P =",p,"n =",11*p,"signs =",signs(p))
        else:print("P =",p,"outside the splitting criterion")
