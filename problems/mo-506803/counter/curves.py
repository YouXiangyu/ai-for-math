"""Independent identity using the negative cross term: 4|h|nD^2=M*w^2+L*v^2."""
from math import gcd,isqrt
from sympy import symbols, factorint
from sympy.solvers.diophantine.diophantine import diop_ternary_quadratic
import sys
from pathlib import Path
X,Y,Z=symbols("X Y Z")

def issq(x,p):
    return pow(x%p,(p-1)//2,p) != p-1
def conic_local(a,b,c):
    # necessary for primitive solutions over odd p, for pairwise coprime inputs
    for k,i,j in ((a,b,c),(b,a,c),(c,a,b)):
        for p,e in factorint(abs(k)).items():
            if p>2 and e%2 and (i*j)%p and not issq(-i*j,p):
                return False
    return True

def add(a,b,t=1): return (a[0]+t*b[0],a[1]+t*b[1])

def reduce_basis(F,a,b):
    # Replace the longer vector with a shortest translate by the other.
    while 1:
        if F(*a)>F(*b): a,b=b,a
        neg=F(*add(b,a,-1)); pos=F(*add(b,a,1))
        if min(neg,pos)>=F(*b): return a,b
        t=-1 if neg<pos else 1
        while F(*add(b,a,2*t)) < F(*add(b,a,t)): t*=2
        lo,hi=sorted((0,2*t))
        while hi-lo>3:
            i=lo+(hi-lo)//3; j=hi-(hi-lo)//3
            if F(*add(b,a,i)) < F(*add(b,a,j)): hi=j
            else: lo=i
        b=min([add(b,a,k) for k in range(lo,hi+1)]+[add(b,a,-1),add(b,a,1)],key=lambda q:F(*q))

def coefficients(F):
    a=F(1,0); e=F(0,1)
    c=(F(1,1)+F(1,-1))//2-a-e
    bd=F(1,1)-a-e-c
    b=(F(2,1)-16*a-e-4*c-2*bd)//6
    return [a,b,c,bd-b,e]

def quartics(n,H):
    factors=list(factorint(n))
    squares={p*p%n:p for p in range(n)}
    count=0
    for s in range(1,H+1):
        for r in range(-H,H+1):
            if gcd(r,s)!=1 or r in (0,s,2*s): continue
            if max(abs(r),s)>max(abs(r-2*s),abs(r-s)): continue
            h=r*r-2*s*s; j=(r-s)*(r-2*s); k=r*s
            M=r*r+2*s*s; L=3*r*r-8*r*s+6*s*s

            if h*j>0 and h*k<0: continue
            if (-M*L)%n not in squares or ((k*L+j*M)*h*L)%n not in squares: continue
            if not conic_local(L,M,-4*abs(h)*n): continue
            if not conic_local(j,-k,h): continue
            v0,w0,y0=diop_ternary_quadratic(j*X*X-k*Y*Y+h*Z*Z)
            if y0 is None or y0==0: continue
            v0,w0,y0=map(int,(v0,w0,y0))
            assert j*v0*v0-k*w0*w0+h*y0*y0==0
            def param(p,q):
                return (-j*v0*p*p+2*k*w0*p*q-k*v0*q*q, j*w0*p*p-2*j*v0*p*q+k*w0*q*q, y0*(j*p*p-k*q*q))
            assert h*h*((v0+w0)**4 + (2*y0)**4 + (v0-w0)**4) == 2*(L*v0*v0+M*w0*w0)**2
            def F(p,q):
                v,w,y=param(p,q)
                return abs(h)*(L*v*v+M*w*w)
            # For primitive (v0,w0,y0), reduce the quadratic parametrization:
            # p*w0 - q*v0 = 0 mod y0. This decreases coefficient heights.
            c0=gcd(w0,y0)
            m0=abs(y0)//c0
            k0=v0*pow(w0//c0,-1,m0)%m0
            def base(i,t): return (m0*i+k0*t,c0*t)
            if gcd(y0,n)!=1:
                c0,m0,k0=1,1,0
            bases=[(base(1,0),base(0,1))]
            for prime in factors:
                current=[]
                for u,v in bases:
                    roots=[rr for rr in range(prime) if F(*add(v,u,rr))%prime==0]
                    infinity=F(*u)%prime==0
                    if len(roots)==prime and infinity:
                        current.append((u,v))
                    else:
                        current.extend([((prime*u[0],prime*u[1]),add(v,u,rr)) for rr in roots])
                        if infinity: current.append((u,(prime*v[0],prime*v[1])))
                bases=current
            for a,b in bases:
                a,b=reduce_basis(F,a,b)
                def G(i,t):
                    p,q=add((a[0]*i,a[1]*i),b,t)
                    return F(p,q)//n
                coeff=coefficients(G)
                g=gcd(*coeff)
                div=1
                for prime,e in factorint(g).items(): div*=prime**(e//2)
                coeff=[x//(div*div) for x in coeff]
                def ev(x,y): return sum(z*x**(4-i)*y**i for i,z in enumerate(coeff))
                assert ev(3,-2)*div**2==G(3,-2)
                for mod in [16,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
                    sq={i*i%mod for i in range(mod)}
                    if mod==16:
                        if not any(ev(i,t)%mod in sq for i in range(mod) for t in range(mod) if (i|t)&1): break
                    elif coeff[0]%mod not in sq and not any(ev(i,1)%mod in sq for i in range(mod)): break
                else:
                    count+=1
                    yield (*coeff,r,s,v0,w0,y0,*a,*b,div)
if __name__=='__main__':
    n,H=map(int,sys.argv[1:])
    out=sorted(quartics(n,H),key=lambda x:max(map(abs,x[:5])))
    print('quartics',len(out),'best',out[:3])
    Path(f'curves-{n}.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in out),encoding='ascii')
