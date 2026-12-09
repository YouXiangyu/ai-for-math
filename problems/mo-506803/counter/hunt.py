from math import isqrt,gcd
import sys
from pathlib import Path
from baseline import check

def hunt(row,n,H):
    a,b,c,d,e,r,s,v0,w0,y0,pp,qq,pt,qt,div=row
    def f(x,y): return (((a*x+b*y)*x+c*y*y)*x+d*y**3)*x+e*y**4
    def recover(x,y,t):
        p=pp*x+pt*y; q=qq*x+qt*y
        h=r*r-2*s*s; j=(r-s)*(r-2*s); k=r*s
        v=-j*v0*p*p+2*k*w0*p*q-k*v0*q*q
        w=j*w0*p*p-2*j*v0*p*q+k*w0*q*q
        z=y0*(j*p*p-k*q*q)
        coords=abs((v+w)*h),abs(2*z*h),abs((v-w)*h),t*div
        g=gcd(*coords)
        out=[i//g for i in coords]
        out[:3]=sorted(out[:3])
        check(n,*out)
        return [n,*out]
    for x,y in [(1,0),(0,1)]:
        t=isqrt(f(x,y))
        if t*t==f(x,y): return recover(x,y,t)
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
            val=f(x,y); t=isqrt(val)
            if t*t==val: return recover(x,y,t)
if __name__=='__main__':
    n,H=map(int,sys.argv[1:])
    for i,raw in enumerate(Path(f'curves-{n}.txt').read_text().splitlines()):
        hit=hunt(list(map(int,raw.split())),n,H)
        if hit:
            print('index',i,hit)
            Path(f'hits-curve-{n}.txt').write_text(' '.join(map(str,hit))+'\n',encoding='ascii')
            break
    else: print('no hit')
