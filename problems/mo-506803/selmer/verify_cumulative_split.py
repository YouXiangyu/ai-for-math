"""Cumulative fourth-descent signs and a direct local Selmer check for products of split primes."""
from itertools import combinations
from math import prod
import sys
sys.dont_write_bytecode=True
from verify_split_11p import W,GEN,check_old,inside,signs
from verify_fourth_slope import check, code, span, image, leg
from verify_fixed_1019 import basis,orth

def report(ps,ordinary=False):
    check(ps and len(set(ps))==len(ps) and all(inside(p) for p in ps),"invalid split prime list")
    r=len(ps);h=prod(ps);n=11*h;A=72*n;B=68*n
    adj=[sum(1<<j for j,q in enumerate(ps) if j!=i and leg(q,p)<0) for i,p in enumerate(ps)]
    L=[x^((x.bit_count()%2)<<i) for i,x in enumerate(adj)]
    t=r-len(basis(L))
    sg=tuple(prod(v) for v in zip(*(signs(p) for p in ps)))
    if ordinary:
        # Independent local-image computation from the full support, without graph equations.
        gens=[*GEN,*ps];m=len(gens)
        data={0:[-A],2:[0,-A,5*h],3:[-A,-750*h],11:[0,-A],17:[0,-A]}
        data.update({p:[0,-A] for p in ps})
        ker=orth(L,r)
        oldplus=[*W]
        for u in ker:
            z=prod(p for j,p in enumerate(ps) if u>>j&1)
            oldplus.extend([(z,1),(1,z)])
        def mask(x):
            v=int(x<0);x=abs(x)
            for j,q in enumerate(gens[1:],1):
                while x%q==0:x//=q;v^=1<<j
            check(x==1);return v
        eq=[]
        for q,xx in data.items():
            space=span(image(x,A,B,q) for x in xx)
            check(len(space)==(2 if q==0 else 8 if q==2 else 4),"local size",q)
            check(all(8*code(a,q)+code(b,q) in space for a,b in oldplus),"candidate membership",q)
            ss=[code(g,q) for g in gens]
            for row in orth(space,6):
                eq.append(sum(((x&row).bit_count()%2)<<i for i,x in enumerate([8*v for v in ss]+ss)))
        check(2*m-len(basis(eq))==3+2*t==len(basis([mask(a)+(mask(b)<<m) for a,b in oldplus])),
              "full local Selmer calculation",ps,t)
    return t,sg,[(ps[i],ps[j]) for i in range(r) for j in range(i) if adj[i]>>j&1]
def decision(t,sg):
    if -1 in sg[:2]:return "no point on slope 3"
    if t==1 and sg[2]<0:return "original point by the cited low-corank theorem"
    return "undecided"
def direct_tangents():
    """Independent Cassels tangent calculations directly on two small twists and their products."""
    import cassels1019 as ct
    from verify_fixed_1019 import sign_at_infinity
    rows=[
     ((433,),[[(1,53,25),(1,84,46),(1,2,338)],[(1,88,18),(1,122,18),(1,23,407)]]),
     ((2473,),[[(1,2,80),(1,194,64),(1,158,478)],[(1,132,82),(1,290,6),(1,62,968)]]),
     ((433,2473),[[(1,639,1643),(1,4062,1544),(1,386,16738)],
                  [(1,2420,1794),(1,6078,1034),(1,30,20592)]]),
     ((433,1753,6073),[[(1,7555,109183),(1,260132,13378),(1,53294,1081054)],
                       [(1,5412,135770),(1,396350,26958),(1,2506,1351064)]])]
    for ps,tangents in rows:
        n=11*prod(ps);ct.A=72*n;ct.B=68*n
        ct.classes=[(-51,3,-17),(-22,2,-11),(34,22,187)];ct.tangents=tangents
        contributions=[];sg=[]
        for i in range(2):
            ct.forms(i)  # Check primitive tangent forms at the supplied rational conic points.
            real=sign_at_infinity(ct.classes,ct.A,ct.B,i)
            for j in range(i+1,3):
                other=ct.classes[j];ls=[]
                if sum(q<0 and v<0 for q,v in zip(real,other))%2:ls.append(0)
                for p in (2,3,11,17,*ps):
                    if any(code(v,p) for v in other):
                        ev=ct.local_witness(i,p)[-1]
                        if sum(ct.hilb(q,v,p) for q,v in zip(ev,other))%2:ls.append(p)
                contributions.append(ls);sg.append((-1)**len(ls))
        check(tuple(sg)==report(ps)[1],"independent Cassels tangent comparison",ps)
        print("Direct tangent contribution places for",n,":",contributions,"signs",tuple(sg))
if __name__=="__main__":
    check_old();direct_tangents()
    for ps in [(185233,),(433,2473),(433,1753,6073),(433,577,2161,5857)]:
        t,sg,edges=report(ps,True)
        check(t==1 and sg==(1,1,-1),"positive example",ps)
        print("n =",11*prod(ps),"edges =",edges,"cumulative =",sg,decision(t,sg))
    ps=(433,1753,6073)
    for k in (1,2):
        for subset in combinations(ps,k):
            t,sg,_=report(subset,True)
            check(-1 in sg[:2],"proper subproduct",subset)
    print("All six nonempty proper subproducts of the three-prime example have no point on this fibre.")
    if sys.argv[1:]:
        ps=tuple(map(int,sys.argv[1:]));t,sg,edges=report(ps,True)
        print("n =",11*prod(ps),"Selmer dimension =",3+2*t,"signs =",sg,"edges =",edges,decision(t,sg))
