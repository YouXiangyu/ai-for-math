"""Verify the three seed descents and the finite spectrum calculations in SameClassProducts.md."""
import sys
from math import prod
from itertools import combinations
from fractions import Fraction
sys.dont_write_bytecode=True
from verify_fourth_slope import check,code,span,image,leg,prime
from verify_fixed_1019 import basis,orth,factors

q0=131
records=[
    (3,1,131,
     {0:[-9432],2:[0,-9432,5],3:[-9432,-8907],17:[0,-9432],131:[0,-9432]}),
    (-7,6,131,
     {0:[0],2:[0,-220997,Fraction(5,4)],3:[0,2],7:[0,-220997],
      11:[0,2],13:[0,2],97:[-220997,-220900],131:[0,-220997],241:[0,-220997]}),
    (-91,6,1,
     {0:[0],2:[0,-73335535,Fraction(5,4)],3:[0,-73335534],5:[0,3],
      7:[0,3],13:[0,5],17:[0,3],19:[0,8],97:[0,5],499:[0,2],
      881:[0,3],9337:[8,-73326198]})
]
mods=[3,5,7,11,13,17,19,97,241,499,881,9337]

def seed(a,b,n,data,det):
    U,V=a*(a+b),b*(a-b);H=a*a-2*a*b-b*b;K=H+4*b*b;G=4*a*a-H
    A,B=n*U*K,n*V*G
    ps=sorted({2}.union(*(factors(t) for t in [n,a,b,a+b,a-b,H,K,G])))
    check(sorted(data)==[0,*ps],"support",a)
    gens=[-1,*ps]; rows=[]
    for p,xx in data.items():
        local=span(image(x,A,B,p) for x in xx)
        check(len(local)==(2 if p==0 else 8 if p==2 else 4),"image order",a,p)
        check(code(-G*K,p)*8+code(H*K,p) in local,"target",a,p)
        vals=[code(i,p) for i in gens];cols=[8*v for v in vals]+vals
        for z in orth(local,6):
            rows.append(sum(((z&t).bit_count()&1)<<j for j,t in enumerate(cols)))
    check(2*len(gens)-len(basis(rows))==3,"ordinary dimension",a)
    aa=int(leg(U*K,q0)<0);bb=int(leg(V*G,q0)<0)
    check(aa==1 and bb==(1-det) and leg(H*K,q0)==leg(-G*K,q0)==1,"complement",a)
    print((a,b),"seed",n,"ordinary dimension 3, target present, comparison determinant",det)

def mul(L,V):
    return [sum(((l&sum(((v>>j)&1)<<i for i,v in enumerate(V))).bit_count()&1)<<j
                for j in range(len(L))) for l in L]

def tournament(L):
    r=len(L)
    check(all(not (i.bit_count()%2) for i in L),"row sums")
    check(all(((L[i]>>j)^(L[j]>>i))&1 for i in range(r) for j in range(i)),"reciprocity")

def main():
    for (a,b,n,data),det in zip(records,[0,1,1]):seed(a,b,n,data,det)
    E=list(combinations(range(3),2)); histogram=[0,0]
    for bits in range(8):
        L=[0]*3
        for t,(i,j) in enumerate(E):
            if bits>>t&1:i,j=j,i
            L[i]^=1<<j|1<<i
        tournament(L)
        L2=mul(L,L)
        ker0=3-len(basis(L))-1
        ker4=3-len(basis([L2[i]^L[i]^(1<<i) for i in range(3)]))
        check((ker0>0)!=(ker4>0),"one matching spectrum")
        histogram[int(ker4>0)]+=1
    M=["10100","11000","01100","11110","11110"]
    L=[sum((v=="1")<<i for i,v in enumerate(s)) for s in M];tournament(L)
    L2=mul(L,L)
    check(5-len(basis(L))>1 and len(basis([L2[i]^L[i]^(1<<i) for i in range(5)]))<5,
          "both spectra for five")
    print("three-prime tournament cases, split/irreducible spectra:",histogram)
    print("five-prime obstruction matrix verified")
    check(all(prime(p) for p in mods),"modulus")
    print("unified prime-class modulus:",8*prod(mods))
    print("reference Legendre signs at odd modulus primes:",[leg(131,p) for p in mods])

if __name__=="__main__":main()
