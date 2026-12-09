"""Parametrize the positive D-conic first, in contrast to round one's y-conic."""
from pathlib import Path
from math import isqrt,gcd,lcm
import sys
sys.dont_write_bytecode=True
prev=Path(__file__).resolve().parent.parent/'counter'
sys.path.insert(0,str(prev))
from curves import X,Y,Z,diop_ternary_quadratic,conic_local,coefficients,reduce_basis,add,factorint
from baseline import check

def normalized_point(A,B,C):
    # Clear common square factors in the three projective coordinates.
    # At every prime choose the minority parity for the three coefficients.
    coeff=[A,B,-C]
    scales=[1,1,1]
    fac=[factorint(abs(x)) for x in coeff]
    for p in set().union(*fac):
        v=[fa.get(p,0) for fa in fac]
        parity=int(sum(u%2 for u in v)>=2)
        high=max(v)
        high+=(high-parity)%2
        for i,e in enumerate(v):
            scales[i]*=p**((high+(e-parity)%2-e)//2)
    t=[a*u*u for a,u in zip(coeff,scales)]
    g=gcd(*t)
    a,b,c=[u//g for u in t]
    assert gcd(a,b)==gcd(b,c)==gcd(c,a)==1
    xyz=diop_ternary_quadratic(a*X*X+b*Y*Y+c*Z*Z)
    if xyz[0] is None: return None,None,None
    x,y,z=[int(val)*k for val,k in zip(xyz,scales)]
    assert A*x*x+B*y*y==C*z*z
    return x,y,z

def reverse(n,H):
    squares={p*p%n for p in range(n)}
    for s in range(1,H+1):
        for r in range(-H,H+1):
            if gcd(r,s)!=1 or r in (0,s,2*s): continue
            if max(abs(r),s)>max(abs(r-2*s),abs(r-s)): continue
            h=r*r-2*s*s; j=(r-s)*(r-2*s); k=r*s
            M=r*r+2*s*s; L=3*r*r-8*r*s+6*s*s
            if h*j>0 and h*k<0: continue
            if (-M*L)%n not in squares or ((k*L+j*M)*h*L)%n not in squares: continue
            if not conic_local(L,M,-4*abs(h)*n) or not conic_local(j,-k,h): continue
            v,w,d=normalized_point(L,M,4*abs(h)*n)
            if d is None or d==0: continue
            v,w,d=map(int,(v,w,d))
            g=gcd(v,w,d)
            v,w,d=v//g,w//g,d//g
            assert L*v*v+M*w*w==4*abs(h)*n*d*d
            def f(p,q):
                V=-L*v*p*p-2*M*w*p*q+M*v*q*q
                W=L*w*p*p-2*L*v*p*q-M*w*q*q
                return h*(k*W*W-j*V*V)
            a0=gcd(w,d)
            m0=abs(d)//a0
            k0=v*pow(w//a0,-1,m0)%m0
            a,b=reduce_basis(lambda p,q:L*p*p+M*q*q,(m0,0),(k0,a0))
            def F(i,t):
                p,q=add((a[0]*i,a[1]*i),b,t)
                return f(p,q)
            coeff=coefficients(F)
            g=gcd(*coeff)
            div=1
            for prime,e in factorint(g).items(): div*=prime**(e//2)
            coeff=[x//(div*div) for x in coeff]
            def ev(x,y): return sum(z*x**(4-i)*y**i for i,z in enumerate(coeff))
            assert ev(3,-2)*div**2==F(3,-2)
            for mod in (16,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59):
                sq={i*i%mod for i in range(mod)}
                if mod==16:
                    if not any(ev(i,t)%mod in sq for i in range(mod) for t in range(mod) if (i|t)&1): break
                elif coeff[0]%mod not in sq and not any(ev(i,1)%mod in sq for i in range(mod)): break
            else: yield (*coeff,r,s,v,w,d,*a,*b,div)

def hunt(row,n,H):
    a,b,c,d,e,r,s,v0,w0,d0,pp,qq,pt,qt,div=row
    def f(x,y): return (((a*x+b*y)*x+c*y*y)*x+d*y**3)*x+e*y**4
    def recover(x,y,t):
        p=pp*x+pt*y; q=qq*x+qt*y
        h=r*r-2*s*s; M=r*r+2*s*s; L=3*r*r-8*r*s+6*s*s
        v=-L*v0*p*p-2*M*w0*p*q+M*v0*q*q
        w=L*w0*p*p-2*L*v0*p*q-M*w0*q*q
        z=d0*(L*p*p+M*q*q)
        coords=abs((v+w)*h),abs(2*t*div),abs((v-w)*h),abs(2*h*z)
        g=gcd(*coords)
        out=[i//g for i in coords]
        out[:3]=sorted(out[:3])
        check(n,*out)
        return [n,*out],(x,y),row
    for x,y in [(1,0),(0,1)]:
        val=f(x,y)
        if val<0: continue
        t=isqrt(val)
        if t*t==val: return recover(x,y,t)
    masks=[]
    for mod in (64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        sq={i*i%mod for i in range(mod)}
        rep=((1<<(((2*H+1+mod-1)//mod)*mod))-1)//((1<<mod)-1)
        if mod in (64,9):
            pattern=[sum(1<<((x+H)%mod) for x in range(mod) if gcd(x,y,mod)==1 and f(x,y)%mod in sq) for y in range(mod)]
        else:
            good=[x for x in range(mod) if f(x,1)%mod in sq]
            pattern=[sum(1<<((x+H)%mod) for x in range(1,mod)) if a%mod in sq else 0]+[sum(1<<((x*y+H)%mod) for x in good) for y in range(1,mod)]
        masks.append((sum(r.bit_count() for r in pattern)/mod**2,mod,[v*rep for v in pattern]))
    masks.sort()
    for y in range(1,H+1):
        bits=(1<<(2*H+1))-1
        for _,mod,m in masks:
            bits &=m[y%mod]
            if not bits: break
        while bits:
            u=bits&-bits; bits-=u; x=u.bit_length()-1-H
            if gcd(x,y)!=1: continue
            val=f(x,y)
            if val<0: continue
            t=isqrt(val)
            if t*t==val: return recover(x,y,t)
if __name__=='__main__':
    H,K=map(int,sys.argv[1:3])
    for n in map(int,sys.argv[3:]):
        rows=sorted(reverse(n,H),key=lambda x:max(map(abs,x[:5])))
        for i,row in enumerate(rows):
            hit=hunt(row,n,K)
            if hit:
                print(n,'hit',i,hit,flush=True)
                Path(f'evidence-{n}.txt').write_text(str((n,H,K,i,hit)),encoding='ascii')
                break
        else: print(n,'no hit',len(rows),flush=True)
