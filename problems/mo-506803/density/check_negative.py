"""Finite checks for the residue list in NegativeQuartics.md, using only integers."""
from pathlib import Path
from math import gcd, isqrt, prod
import re


def require(flag,*args):
    if not flag:
        raise ArithmeticError(args)


def symbol(x,n):
    require(n>0 and n%2==1,'denominator',n)
    s=1
    x%=n
    while x:
        while not x%2:
            x//=2
            if n%8 in (3,5):
                s=-s
        if x%4==n%4==3:
            s=-s
        x,n=n%x,x
    return s if n==1 else 0


def forms(x,y):
    a,b=-(x*x+5*y*y),4*y*y
    H=(a-b)**2-2*b*b
    K=H+4*b*b
    G=4*a*a-H
    require(H==(x*x+7*y*y)**2+(2*x*y)**2,'norm')
    return a,b,H,K,G


def crt(eqs):
    x,m=0,1
    for r,p in eqs:
        x+=m*((r-x)*pow(m,-1,p)%p)
        m*=p
    return x,m


def check(ps,table):
    n=prod(ps)
    n0=n//gcd(n,3)
    eqx=[(13,27),(1,7),(1,5)]
    eqy=[(1,27),(0,7),(0,5)]
    for p in ps:
        if p>7:
            eqx.append((table[p],p))
            eqy.append((1,p))
    x=crt(eqx)[0]
    y=crt(eqy)[0]
    eps=symbol(forms(x,y)[2],n0)*(-1 if n!=n0 else 1)
    require(abs(eps)==1,'sign',n)
    x,m=crt(eqx+[(1,4)])
    y=crt(eqy+[(0 if eps==1 else 2,4)])[0]
    while gcd(x,y)!=1:
        x+=m
    a,b,H,K,G=forms(x,y)
    U,V=a*(a+b),b*(a-b)
    require(K%27==18 and H%27==8 and G%27==1,'3-adic',n)
    K0=K//9
    require(gcd(H,K0)==gcd(H,G)==gcd(K0,G)==gcd(H*K0*G,210*n)==1,'gcd',n)
    require(symbol(-n*U,H)==symbol(n*V,K0)==symbol(n*U,G)==1,'Jacobi',n)
    require((-G*K)%8==5 and H*K%8==1,'2-adic',n)


def main():
    doc=Path(__file__).with_name('NegativeQuartics.md').read_text(encoding='utf8')
    rows=re.findall(r'\((\d+),(\d+)\)',doc.split('~~~text')[1].split('~~~')[0])
    table={int(p):int(x) for p,x in rows}
    primes=[p for p in range(11,577) if p!=29 and all(p%i for i in range(2,isqrt(p)+1))]
    require(sorted(table)==primes and len(rows)==len(primes)==100,'list')
    for p,r in table.items():
        a,b,H,K,G=forms(r,1)
        require(a*(a+b)*(a-b)*H*K*G%p and
                pow(-G*H,(p-1)//2,p)==pow(K*H,(p-1)//2,p)==1,'root',p,r)
    cases=[[],[3],[7],[3,7]]+[[q] for q in primes]+[[3,q] for q in primes]
    cases.extend([[7,11,41],[3,7,13,73],[17,97,113],[3,7,17,41,97,113]])
    for ps in cases:
        check(ps,table)
    print('Good residues:',len(table),'CRT and Jacobi checks:',len(cases))


if __name__=='__main__':
    main()
