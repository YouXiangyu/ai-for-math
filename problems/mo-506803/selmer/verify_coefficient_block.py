"""Exact finite checks for CoefficientPrimeBlock.md and the margin in JointSixBound.md."""
from fractions import Fraction
from math import isqrt,prod
from verify_fourth_slope import check,prime,leg

bad={7,11,13,17,19,23,31,37,41,59,61,79,89,97}

def choices(p):
    square={x*x%p for x in range(1,(p+1)//2)}
    out={}
    for x in range(p):
        a=-(x*x+5)%p;b=4
        U=a*(a+b)%p;V=b*(a-b)%p
        H=((a-b)**2-2*b*b)%p;K=(H+4*b*b)%p;G=(4*a*a-H)%p
        if U*V*H*K*G%p==0:continue
        if -G*H%p not in square or K*H%p not in square or U*H%p in square:continue
        t=int(V*H%p not in square)
        out.setdefault(t,x)
        if len(out)==2:break
    return out

def rank(rows):
    v={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in v:
                v[i]=x
                break
            x^=v[i]
    return len(v)

def mm(A,B):
    n=len(B)
    return [sum((((a&sum(((B[j]>>i)&1)<<j for j in range(n))).bit_count())&1)<<i
                for i in range(n)) for a in A]

def det_diagonal(rows):
    A=rows[:]; t=[]
    for i in range(len(A)):
        mask=(1<<(i+1))-1
        x=int(rank([j&mask for j in A[:i+1]])==i)
        A[i]^=x<<i;t.append(x)
        check(rank([j&mask for j in A[:i+1]])==i+1,"pivot",i)
    check(rank(A)==len(A),"completed diagonal")
    return t

def block(core,ps):
    n=len(ps); L=[];e=[];m=[]
    for i,p in enumerate(ps):
        row=sum(int(leg(q,p)<0)<<j for j,q in enumerate(ps) if i!=j)
        L.append(row ^ ((row.bit_count()%2)<<i))
        e.append(int(leg(-1,p)<0));m.append(int(leg(core,p)<0))
    H=[L[i]^((e[i]^m[i])<<i) for i in range(n)]
    J=[L[i]^(m[i]<<i) for i in range(n)]
    t=det_diagonal(mm(H,J))
    rows=[H[i]^(t[i]<<(n+i)) for i in range(n)]+[(1<<i)^(J[i]<<n) for i in range(n)]
    check(rank(rows)==2*n,"global block",ps)
    for i,p in enumerate(ps):
        x=choices(p)[t[i]]
        a,b=-(x*x+5),4
        U,V=a*(a+b),b*(a-b);h=(a-b)**2-2*b*b;k=h+4*b*b;g=4*a*a-h
        check(leg(-g*h,p)==leg(k*h,p)==1 and leg(U*h,p)==-1 and int(leg(V*h,p)<0)==t[i])
        raw_a,raw_b,raw_c=(int(leg(z,p)<0) for z in (core*U*k,core*V*g,core*h*h))
        M=[[e[i]^raw_a,raw_a^raw_b],[raw_a^raw_c,raw_a]]
        conjugate=[[M[0][0]^M[1][0], M[0][0]^M[0][1]^M[1][0]^M[1][1]],
                   [M[1][0],M[1][0]^M[1][1]]]
        check(conjugate==[[e[i]^m[i],t[i]],[1,m[i]]],"coordinate conjugation",p)
    return t

if __name__=="__main__":
    primes=[p for p in range(7,18000) if p!=29 and prime(p)]
    exc={p for p in primes if len(choices(p))!=2}
    check(exc==bad,"finite exceptions",sorted(exc))
    check(18000-129*isqrt(18000)-129-288>0,"Weil threshold")
    print("ordinary primes through 17999:",len(primes),"exceptional:",sorted(exc))
    ps=[p for p in primes if p not in exc]
    for core,subset in [(1,ps[:9]),(3*7*17,ps[10:24]),(11*19*37*97,ps[25:49])]:
        ts=block(core,subset)
        print("full coefficient block rank",2*len(subset),"chosen ones:",sum(ts))
    u=Fraction(13,1)/(Fraction(13)-Fraction(37,100));theta=Fraction(995,1000)
    budget=Fraction(79416344,10**7)+6*u*(1/theta-1)
    check(budget<Fraction(7974,1000) and Fraction(1,2)*(1+theta)+Fraction(1406,10**6)<1)
    print("new primary bound before fixed error < 7.974; aggregate lattice exponent < 1")
