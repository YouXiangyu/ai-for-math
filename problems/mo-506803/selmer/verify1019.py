"""Independent enumeration for n=1019. Does not import the main descent code."""
if not __debug__:
    raise RuntimeError("Run without -O to keep all exact checks active.")

from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from sympy import factorint
n,a,b=1019,-41,12
U,V=a*(a+b),b*(a-b)
H,K,G=a*a-2*a*b-b*b,(a-b)**2+2*b*b,3*a*a+2*a*b+b*b
A,B=n*U*K,n*V*G
m=(-U*V,n*U*H)
assert A-B==n*H**2
S=sorted(factorint(abs(2*A*B*(A-B))).keys())
P=[0]+S
points={0:[0],2:[0,-A,F(5,4)],3:[0,2],19:[0,-A],29:[0,3],41:[0,-A],
    53:[0,-A],163:[0,2],467:[0,2],1019:[0,-A],2521:[-A,-A+2521]}
assert set(P)==set(points)
def code(q,p):
    v=F(q)
    z=v.numerator*v.denominator
    assert z
    if not p:
        return int(z<0)
    odd=0
    while z%p==0:
        odd=1-odd
        z//=p
    if p==2:
        return 4*odd+{1:0,7:1,5:2,3:3}[z%8]
    return 2*odd+int(pow(z,(p-1)//2,p)!=1)
def kum(x,p):
    roots=(0,-A,-B)
    values=[]
    for i,r in enumerate(roots):
        y=x-r if x!=r else prod(x-s for s in roots if s!=r)
        values.append(code(y,p))
    assert values[0]^values[1]^values[2]==0
    return tuple(values[:2])
L={}
for p in P:
    space={(0,0)}
    for x in points[p]:
        z,w=kum(x,p)
        space|={(i^z,j^w) for i,j in space}
    assert len(space)==(2 if p==0 else 8 if p==2 else 4)
    assert (code(m[0],p),code(m[1],p)) in space
    L[p]=space
reps=[s*prod(c) for s in (1,-1) for k in range(len(S)+1) for c in combinations(S,k)]
loc=[[code(x,p) for p in P] for x in reps]
surv=[(x,y) for x,s in zip(reps,loc) for y,t in zip(reps,loc)
      if all((s[i],t[i]) in L[p] for i,p in enumerate(P))]
def sf(q):
    return (-1 if q<0 else 1)*prod(p for p,e in factorint(abs(q)).items() if e%2)
print('A,B; S; m:',A,B,S,m,(sf(m[0]),sf(m[1])))
print('surviving square-class pairs:',surv)
tor={(1,1),(sf(A*B),sf(A)),(sf(-A),sf(A*(A-B))),(sf(-B),sf(A-B))}
print('torsion:',tor)
assert len(surv)==8 and len(tor)==4 and tor.issubset(surv)
assert (sf(m[0]),sf(m[1])) in set(surv)-tor
print('All 2^22 pairs enumerated. Dimension 3; covering is outside the two-torsion image.')
