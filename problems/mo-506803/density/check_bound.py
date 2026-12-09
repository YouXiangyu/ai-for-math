"""Construct and audit fixed-coefficient examples in BoundedDefect.md.

Python 3.10+ and SymPy. No network or file output. All prime factors used
for the actual descent are certified by the Lucas checks in verify_terminal.
A bounded search is optional and has no bearing on the universal bound.
"""
from pathlib import Path
from math import gcd, prod
from functools import cache
import sys
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selmer'))
sys.path.insert(0,str(ROOT/'conditional'))
from verify_terminal import certify_prime
from selmer import local, pair, basis, orth, sqclass, dim


def require(b,*msg):
    if not b:
        raise ArithmeticError(msg)


def chi(a,p):
    return int(sp.legendre_symbol(a,p))


def bit(a,p):
    v=chi(a,p)
    require(v!=0,'nonunit',a,p)
    return int(v<0)


@cache
def factor(v):
    raw={int(p):int(e) for p,e in sp.factorint(abs(v)).items()}
    require(prod(p**e for p,e in raw.items())==abs(v),'incomplete factorization')
    for p in raw:
        certify_prime(p)
    return raw


def shape(a,b):
    P,M=a+b,a-b
    H,K,G=M*M-2*b*b,M*M+2*b*b,P*P+2*a*a
    return a*P,b*M,H,K,G


def crt(eqs):
    r=0
    modulus=1
    for c,m in eqs:
        r+=modulus*((c-r)*pow(modulus,-1,m)%m)
        modulus*=m
    return r,modulus


def setup(n):
    ps=sorted(factor(n))
    require(n>1 and gcd(n,290)==1 and prod(ps)==n,'input',n)
    delta=int(n%3==0)
    n0=n//3**delta
    exceptional=sorted(set(ps)&{17,41,97})
    E=prod(exceptional)
    n1=n0//E
    j,e={(1,0):(2,1),(2,0):(1,2),(1,1):(3,1),(2,1):(1,1)}[n0%3,delta]
    ell=next(int(t) for t in sp.primerange(101,5000) if n%t and
             (n%8 not in (3,7) or (t*3**j)%4=={3:1,7:3}[n%8]))
    b=128*3**j*7**(2*int(7 in ps))*ell
    a3={(1,0):1,(2,0):b//3,(1,1):b//27,(2,1):-b//3}[n0%3,delta]
    eqs=[(a3,27),(1,ell)]
    eps=1
    for p in ps:
        if p==3: continue
        if p==7:
            c=next(i for i in range(1,7) if chi(i*(b//49),7)<0)
            eqs.append((c,7))
        elif p in exceptional:
            k=next(k for k in range(p) if shape(k,1)[2]%p==0)
            c=next(c for c in [b*k+i*p for i in range(p)] if
                   chi((shape(c,b)[2]//p)*(n//p)*shape(c,b)[0],p)==1)
            eqs.append((c,p*p))
        else:
            for k in range(2,p-1):
                U,V,H,K,G=shape(k,1)
                if chi(-G*H,p)==chi(K*H,p)==1 and chi(V*H,p)==-1:
                    eps*=chi(H,p)
                    eqs.append((k*b,p))
                    break
            else:
                raise ArithmeticError(('residue',p))
    eqs.append((1 if eps>0 else 5,8))
    initial,step=crt(eqs)
    if initial<3*b: initial+=((3*b-initial)//step+1)*step
    S=[-1,2,*sorted(set(ps)|{3,ell})]
    used=set(S)
    def candidates():
        for q in sp.primerange(101,50000):
            q=int(q)
            if q not in used: yield q
    rows=[]
    fixed={'a':[],'P':[],'K':[]}
    def add(q,label,value):
        require(q not in used,'reused prime',q)
        used.add(q)
        fixed[label].append(q)
        # We check exact order at the final input; no need to choose a lift yet.
        eqs.append((value,q))
    for q in candidates():
        if len(rows)==len(S)-1: break
        if chi(-n,q)!=1:continue
        val=sum(bit(s,q)<<i for i,s in enumerate(S))
        if len(basis(rows+[val]))>len(rows):
            rows.append(val)
            add(q,'a',0)
    require(len(rows)==len(S)-1,'control rank')
    star=next(q for q in candidates() if q%8==5 and chi(-n,q)==1)
    add(star,'P',-b)
    for label,z in zip(('a','P','K'),(initial,initial+b,shape(initial,b)[3])):
        if sp.jacobi_symbol(-n,z)==1:
            if label!='K':
                q=next(q for q in candidates() if q%8==1 and chi(n,q)==-1)
                add(q,label,0 if label=='a' else -b)
            else:
                q=next(q for q in candidates() if q%8==3 and chi(n,q)==1)
                v=next(int(u) for u in sp.sqrt_mod(-2,q,all_roots=True) if chi(int(u),q)==1)
                add(q,label,b*(v+1))
    base,mod=crt(eqs)
    if base<=3*b:base+=((3*b-base)//mod+1)*mod
    return dict(n=n,b=b,e=e,E=E,base=base,mod=mod,S=S,fixed=fixed,star=star)


def quotients(data,index):
    a=data['base']+index*data['mod'];b=data['b']
    U,V,H,K,G=shape(a,b)
    fixed=data['fixed']
    val=(a,a+b,K,a-b,G,H)
    div=(*(prod(fixed[l]) for l in ('a','P','K')),1,3**data['e'],data['E'])
    require(all(x%d==0 for x,d in zip(val,div)),'bad quotient')
    return a,tuple(x//d for x,d in zip(val,div))


def audit(data,index):
    n,b=data['n'],data['b']
    a,zz=quotients(data,index)
    require(gcd(prod(zz),data['mod'])==1 and min(zz)>1,'collision')
    U,V,H,K,G=shape(a,b)
    require(gcd(a,b)==1 and a>3*b,'slope')
    A,B=n*U*K,n*V*G
    require(A-B==n*H*H and A>B>0,'jacobian')
    blocks=[sorted(factor(x)) for x in zz]
    r=sum(map(len,blocks))
    require(r<=25 and len(set(sum(blocks,[])))==r and
            all(prod(row)==z for row,z in zip(blocks,zz)),'squarefree bound')
    require(all(sp.jacobi_symbol(-n,z)==-1 for z in zz[:3]),'missing inert prime')
    allprimes=set(data['S'][1:])|set(sum(blocks,[]))|set(sum(data['fixed'].values(),[]))
    for q in allprimes:certify_prime(q)
    for x in (A,B,A-B):
        for q in allprimes:
            while x%q==0:x//=q
        require(x==1,'support')
    direct=set()
    eqs=[]
    gens=[-1,*sorted(allprimes)]
    for q in [0,*gens[1:]]:
        pts=local(A,B,q)
        require(pts is not None,'local scan',q)
        v=[u[2] for u in pts]
        if len(basis(v+[pair(-U*V,n*U*H,q)]))>dim(q):
            direct.add(q)
        vals=[sqclass(x,q) for x in gens]
        cols=vals+[x<<dim(q) for x in vals]
        for x in orth(v,2*dim(q)):
            eqs.append(sum(((x&c).bit_count()&1)<<i for i,c in enumerate(cols)))
    sel=2*len(gens)-len(basis(eqs))
    # The local tests. Ascertain the last sign in each group independently.
    checks=((),(-1,),(n*V,),(-1,),(n*U,),(-1,-n*U))
    bad=set()
    for primes,chars in zip(blocks,checks):
        for value in chars:
            failures=[q for q in primes if bit(value,q)]
            require(len(failures)%2==0,'reciprocity',value,primes)
            bad.update(failures)
    require(bad==direct,'local mismatch',bad,direct)
    I=sorted(q for q in allprimes if (2*n)%q and A%q==0 and chi(-n,q)==1)
    J=sorted(q for q in allprimes if (2*n)%q and B%q==0)
    N=sorted(q for q in allprimes if (2*n)%q and H%q==0 and chi(-A,q)==1)
    C=sorted(set([-1,2,*factor(n),*J,*N]))
    R=[sum(bit(s,q)<<i for i,s in enumerate(C)) for q in I]
    rank=len(basis(R))
    m=len(data['S'])
    require(rank>=m and m<=len(I)<=m+sum(map(len,blocks[:3]))-3,'rows')
    bound=len(I)+len(C)-2*rank
    require(2<=sel<=bound<=r-3<=22 and (bound-sel)%2==0,'projected',sel,bound)
    print(n,index,'slope',a,b,'r',r,'additional tests',sum(len(v)-1 for v in blocks[1:]),
          'Selmer',sel,'rank bound',bound,'bad places',sorted(bad),flush=True)


def scan(n,limit):
    data=setup(n)
    print('plan',data,flush=True)
    for i in range(limit):
        a,zz=quotients(data,i)
        if min(zz)<=1 or gcd(prod(zz),data['mod'])!=1:continue
        f=prod(zz)
        if any(f%(int(q)**2)==0 for q in sp.primerange(5,2000)):continue
        fs=[sp.factorint(x,limit=20000) for x in zz]
        if any(not sp.isprime(p) or e!=1 for d in fs for p,e in d.items()):continue
        if sum(len(row) for row in fs)>25:continue
        if len(set().union(*fs))!=sum(len(row) for row in fs):continue
        audit(data,i)
        return
    print('No recorded hit within this trial range for',n)


if __name__=='__main__':
    if len(sys.argv)==1:
        for n,i in [(1019,2),(3,1),(41,16)]:
            audit(setup(n),i)
    else:
        for arg in sys.argv[1:]:
            scan(int(arg),80)
