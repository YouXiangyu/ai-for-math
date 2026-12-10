"""A rigorous derivative interval for the rank-one Nakao fibre at n=1187."""
from fractions import Fraction as F
from math import isqrt

SCALE = 10**24
BASE_CONDUCTOR = 1632
N = 1187
CUTOFF = 65536


def ceil_div(a, b):
    return -((-a)//b)


def floor_fixed(q):
    return q.numerator*SCALE//q.denominator


def ceil_fixed(q):
    return ceil_div(q.numerator*SCALE, q.denominator)


def atan_unit_interval(d, terms=10):
    # Even partial sums end in a negative term.
    assert terms % 2 == 0
    value = sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(terms))
    return value, value + F(1, (2*terms+1)*d**(2*terms+1))


def exponential_step(conductor, subdivisions):
    lo5, hi5 = atan_unit_interval(5)
    lo239, hi239 = atan_unit_interval(239)
    pi_lo, pi_hi = 16*lo5-4*hi239, 16*hi5-4*lo239
    prec = 10**12
    root = isqrt(conductor*prec*prec)
    y_lo = 2*pi_lo*prec/((root+1)*subdivisions)
    y_hi = 2*pi_hi*prec/(root*subdivisions)
    assert 0 < y_lo < y_hi < 1
    def taylor(y, terms):
        partial, term = F(1),F(1)
        for j in range(1,terms+1):
            term *= -y/j
            partial += term
        return partial
    lower, upper = floor_fixed(taylor(y_hi,7)),ceil_fixed(taylor(y_lo,8))
    assert 0 < lower < upper < SCALE
    return y_lo, lower, upper


def powers(conductor, subdivisions, limit):
    y_lo,q_lo,q_hi = exponential_step(conductor,subdivisions)
    lo,hi = [SCALE],[SCALE]
    for _ in range(limit):
        lo.append(lo[-1]*q_lo//SCALE)
        hi.append(ceil_div(hi[-1]*q_hi,SCALE))
    return y_lo,lo,hi


def fourier_coefficients(n, limit):
    # E_n is y^2 = x(x+18n)(x+17n). Only n=-1 and n=1187 occur.
    assert n in (-1,N)
    spf=[0]*(limit+1)
    trace={}
    for p in range(2,limit+1):
        if spf[p]: continue
        for j in range(p,limit+1,p):
            if not spf[j]: spf[j]=p
        if p==2 or n % p==0:
            trace[p]=0
            continue
        # At 3 and 17 the minimal cubic has nodal reduction.
        a,b=18*n%p,17*n%p
        nonzero_squares=bytearray(p)
        for t in range(1,p//2+1): nonzero_squares[t*t%p]=1
        zeros=len({0,(-a)%p,(-b)%p})
        positive=sum(nonzero_squares[(x*(x+a)%p)*(x+b)%p] for x in range(p))
        trace[p]=p-zeros-2*positive
    coef=[0,1]+[0]*(limit-1)
    for k in range(2,limit+1):
        p=spf[k]
        rest=k//p
        coef[k]=trace[p]*coef[rest]
        if rest%p==0 and p not in (2,3,17) and n%p:
            coef[k]-=p*coef[rest//p]
    return coef


def base_fricke_sign():
    limit=200
    coeff=fourier_coefficients(-1,limit)
    _,lo,hi=powers(BASE_CONDUCTOR,1,limit+1)
    lower=sum(a*(lo[m] if a>=0 else hi[m]) for m,a in enumerate(coeff))
    upper=sum(a*(hi[m] if a>=0 else lo[m]) for m,a in enumerate(coeff))
    q=F(hi[1],SCALE)
    tail=ceil_fixed(2*(limit+1)*F(hi[limit+1],SCALE)/(1-q)**2)
    assert 3*SCALE<lower-tail<=upper+tail<4*SCALE
    return (3,4)


def derivative_interval():
    coeff=fourier_coefficients(N,CUTOFF)
    parts=4
    end=2*parts*CUTOFF
    y_lo,lo,hi=powers(BASE_CONDUCTOR*N*N,parts,end)
    # E1(y*end) <= exp(-y*end)/(y*end).
    below,above=0,ceil_fixed(F(hi[end],SCALE)/(y_lo*end))
    lower,upper=0,0
    for k in range(end-1,parts-1,-1):
        # Right and left endpoint sums on [k,k+1].
        below+=lo[k+1]//(k+1)
        above+=ceil_div(hi[k],k)
        if k>parts*CUTOFF or k%parts: continue
        m=k//parts
        factor=2*coeff[m]
        smaller,larger=(below,above) if factor>=0 else (above,below)
        lower+=factor*smaller//m
        upper+=ceil_div(factor*larger,m)
    c_lo=parts*y_lo
    q_one=F(hi[parts],SCALE)
    first_tail=CUTOFF+1
    tail=ceil_fixed(4*F(hi[parts*first_tail],SCALE)/(c_lo*first_tail*(1-q_one)))
    return lower-tail,upper+tail,tail


def main():
    print('Base newform at its Fricke fixed point is in',base_fricke_sign(),flush=True)
    l,u,tail=derivative_interval()
    assert 0<l<=u
    print('Certified derivative bracket:',l//SCALE,ceil_div(u,SCALE))
    print('Fixed-point endpoints:',l,u,'scale',SCALE)
    print('Absolute tail bound in fixed-point units:',tail)
    from pathlib import Path
    import json
    from audit import verify
    cases=json.loads(Path(__file__).with_name('witnesses.json').read_bytes())
    entry=next(r for r in cases if r['n']==N)
    assert (entry['a'],entry['b'])==(3,1) and verify(entry)[0]==8
    print('Local covering and full 2-Selmer order 8 verified for slope 3.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    main()
