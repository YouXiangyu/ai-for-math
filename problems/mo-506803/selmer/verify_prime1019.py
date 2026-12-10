"""Arithmetic checks and pointwise tester for PrimeClassFrom1019.md."""
from math import gcd
import sys
sys.dont_write_bytecode=True
from verify_fourth_slope import check, prime, leg, span, symbol_at_root

mods=(3,5,31,83,89,131,12161,14083)
expected=(-1,1,-1,1,1,1,1,-1)
rows=[
    (89,171263363,57877,2617,4),
    (89,60805,253,6,1),
    (171263363,12161,3125377,56,27551),
    (-3028089,60805,12161,6,65)
]

def test(p):
    if not prime(p) or p%8!=3 or p in (*mods,13,29,27551):
        return False
    if tuple(leg(p,q) for q in mods)!=expected:return False
    signs=[symbol_at_root(*r,p) for r in rows]
    return (signs[0],signs[1],signs[2]*signs[3])==(-1,1,-1)

def main():
    check(all(u*u-h*v*v==j*w*w and gcd(u,v)==1 for h,j,u,v,w in rows),"norms")
    check([symbol_at_root(*r,1019) for r in rows]==[-1,1,1,-1],"base signs")
    check(test(1019),"baseline")
    def mask(x):
        return sum((int(x<0) if q==-1 else int(x%q==0))<<i
                   for i,q in enumerate([-1,2,*mods]))
    V=[mask(x) for x in (89,-3506667,171263363,5,60805)]
    check(len(span(V))==32,"five independent characters")
    def wedge(a,b):
        return sum(1<<(10*i+j) for i in range(10) for j in range(i)
                   if ((a>>i&b>>j)^(a>>j&b>>i))&1)
    v,x,y,z,t=V
    check(len(span([wedge(v,y),wedge(v,t),wedge(x,t)^wedge(y,z)]))==8,"three outputs")
    print("four norm identities, five independent characters, central degree 8, and p=1019 checked")
    if len(sys.argv)==1:
        found=[]
        for p in range(3,2_000_002,8):
            if test(p):found.append(p)
            if len(found)>=5:break
        print("first five qualifying primes:",found)
    for arg in sys.argv[1:]:
        p=int(arg)
        print(p,"passes" if test(p) else "outside this criterion")

if __name__=="__main__":main()
