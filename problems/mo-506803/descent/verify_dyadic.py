"""Independent finite check of the dyadic coefficient obstruction.
Python 3.9+, no packages, no file I/O. Basis 1, zeta, zeta^2, zeta^3.
"""
from itertools import product


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def mul(x, y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*h-c*g-d*f, a*f+b*e-c*h-d*g,
            a*g+b*f+c*e-d*h, a*h+b*g+c*f+d*e)


def reduce(x, m):
    return tuple(t % m for t in x)


def at_root(d, e, which):
    delta=(0,1,0,1)
    r=mul((0,0,1,0),(d,e,0,e))
    t=mul(r,r)
    if which=='K':
        check(reduce(t,512)==reduce((-9,-4,0,-4),512),'K lift')
    else:
        check(reduce(tuple(3*x for x in t),512)==reduce((-11,4,0,4),512),'G lift')
    return tuple(reduce(mul(delta,v),64) for v in (t,r,(1,0,0,0)))


def main():
    k=at_root(169,50,'K')
    g=at_root(145,10,'G')
    check(k==((8,55,0,55),(0,23,28,41),(0,1,0,1)),'K coefficients')
    check(g==((40,39,0,39),(0,47,44,17),(0,1,0,1)),'G coefficients')
    squares={((a*a-c*c-2*b*d)%64,2*(a*b-c*d)%64,
              (b*b-d*d+2*a*c)%64,2*(a*d+b*c)%64)
             for a,b,c,d in product(range(32), repeat=4)}
    check(len(squares)==349536,'square table')
    def admissible(row):
        ((u,v,_,w),(_,l,m,h),(_,_,_,_))=row
        return {(A,B,C) for A,B,C in product(range(64),repeat=3)
                if ((A|B|C)&1) and
                (u*A%64,(v*A+l*B+C)%64,m*B%64,(w*A+h*B+C)%64) in squares}
    ks,gs=admissible(k),admissible(g)
    check(len(ks)==len(gs)==256 and not (ks&gs),'intersection')
    print('squares:',len(squares),'K:',len(ks),'G:',len(gs),'both:',len(ks&gs))


if __name__=='__main__':
    main()
