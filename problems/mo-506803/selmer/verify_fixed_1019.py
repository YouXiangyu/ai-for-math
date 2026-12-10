"""Verify specified fixed-coefficient fibres by local Kummer tests and Cassels tangent planes."""
from pathlib import Path
import json,sys
from fractions import Fraction
from itertools import product
from math import isqrt,prod
sys.dont_write_bytecode=True
from verify_fourth_slope import check, code, span, image, rational_square
import cassels1019 as localtools

def basis(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=x
                break
            x^=piv[i]
    return piv

def orth(rows,size):
    piv=basis(rows);out=[]
    for n in range(size):
        if n in piv:continue
        x=1<<n
        for i in sorted(piv):
            if (x&piv[i]).bit_count()%2:x^=1<<i
        out.append(x)
    return out

def factors(x):
    x=abs(x); check(x!=0)
    v=set();p=2
    while p*p<=x:
        while x%p==0:x//=p;v.add(p)
        p=3 if p==2 else p+2
    if x>1:v.add(x)
    return v

def sign_at_infinity(classes,A,B,index):
    C=classes[index];L=localtools.forms(index)
    roots=sorted([-A,-B,0])
    tries=[Fraction(roots[-1]+1),Fraction(roots[0]-1)]
    tries.extend(Fraction(roots[i]+roots[i+1],2) for i in [0,1])
    for x in tries:
        t=[Fraction(q,d) for q,d in zip([x,x+A,x+B],C)]
        if min(t)<=0:continue
        for signs in product([1,-1],repeat=3):
            for e in (32,64,128):
                m=1<<e
                loc=[s*isqrt((z.numerator*m*m)//z.denominator) for z,s in zip(t,signs)]
                vals=[]
                for f,v,w in zip(L,[loc[1],loc[0],loc[0]],[loc[2],loc[2],loc[1]]):
                    approx=f[0]*m+f[1]*v+f[2]*w
                    if abs(approx)<=abs(f[1])+abs(f[2]):break
                    vals.append(-1 if approx<0 else 1)
                if len(vals)==3:return vals
    raise ArithmeticError("real tangent")

def run(row):
    n,pivot=row.get("n",1019),row.get("pivot",1019); a,b=row["a"],row["b"]
    U=a*(a+b);V=b*(a-b);H=a*a-2*a*b-b*b;K=H+4*b*b;G=4*a*a-H
    A=n*U*K; B=n*V*G; check((A,B)==(row["A"],row["B"]))
    C=row["classes"]
    check(rational_square(Fraction(-G*K,C[0][0])) and rational_square(Fraction(H*K,C[0][1])),"target first")
    for v in C:check(rational_square(prod(v)),"triple")
    primes=sorted({2}.union(*(factors(t) for t in [n,a,b,a+b,a-b,H,K,G])))
    check(row["qs"]==[-1,*primes],"bad support")
    check(all(localtools.vp(z,pivot)[0] % 2 for z in (A,B,A-B)),"independent pivot root valuations",a,pivot)
    gens=[-1,*[q for q in primes if q!=pivot]]
    places=[0,*primes]
    rows=[];m=len(gens);cv=[]
    for c,d,_ in C:
        vc=vd=0
        for i,q in enumerate(gens):
            if (c<0 if q==-1 else c%q==0):vc+=1<<i
            if (d<0 if q==-1 else d%q==0):vd+=1<<i
        cc=prod(s for j,s in enumerate(gens) if vc>>j&1)
        dd=prod(s for j,s in enumerate(gens) if vd>>j&1)
        check(rational_square(Fraction(c,cc)) and rational_square(Fraction(d,dd)),"support")
        cv.append(vc|(vd<<m))
    for p in places:
        local=span(image(Fraction(r,s),A,B,p) for r,s in row["local"][str(p)])
        check(len(local)==(2 if p==0 else 8 if p==2 else 4),"local order",a,p)
        for c,d,_ in C:check(8*code(c,p)+code(d,p) in local,"basis locally",a,p)
        # The packing has a fixed 3-bit gap regardless of p.
        cc=[code(w,p) for w in gens]
        columns=[8*v for v in cc]+cc
        for r in orth(local,6):
            rows.append(sum((((v&r).bit_count()&1)<<j) for j,v in enumerate(columns)))
    check(len(basis(cv))==len(cv)==2*m-len(basis(rows)),"normalized dimension",a)
    localtools.A,localtools.B,localtools.classes,localtools.tangents=A,B,C,row["tangents"]
    bits=[[0]*len(C) for _ in C]; contribs={}
    for i in range(len(C)-1):
        localtools.forms(i)  # Check all rational tangent-plane data.
        if any(d<0 for j in range(i+1,len(C)) for d in C[j]):
            s=sign_at_infinity(C,A,B,i)
            for j in range(i+1,len(C)):
                r=sum(e<0 and d<0 for e,d in zip(s,C[j]))%2
                if r:contribs.setdefault((i+1,j+1),[]).append("real")
                bits[i][j]^=r
        for p in primes:
            jj=[j for j in range(i+1,len(C)) if any(code(d,p) for d in C[j])]
            if jj:
                _,_,_,_,lin=localtools.local_witness(i,p)
                for j in jj:
                    f=sum(localtools.hilb(u,d,p) for u,d in zip(lin,C[j]))&1
                    if f:contribs.setdefault((i+1,j+1),[]).append(p)
                    bits[i][j]^=f
        for j in range(i+1,len(C)):bits[j][i]=bits[i][j]
    rk=len(basis(sum(y<<j for j,y in enumerate(row)) for row in bits))
    return (n,a,b),len(C)+2,["".join(map(str,v)) for v in bits], len(C)+2-rk, not any(bits[0]),contribs

if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("fixed_1019_data.json")
    data=json.loads(path.read_text(encoding="utf8"))
    for row in data:
        row["A"],row["B"]=int(row["A"]),int(row["B"])
        row["classes"]=[list(map(int,f)) for f in row["classes"]]
        row["tangents"]=[[list(map(int,q)) for q in f] for f in row["tangents"]]
        print(run(row),flush=True)
