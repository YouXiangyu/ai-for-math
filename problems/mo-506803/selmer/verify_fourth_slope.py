"""Recheck the explicit 2-descent and reference Cassels pairing of FourthDescentFamily.md.

Only integer and rational arithmetic, no third-party modules, no file output.
With arguments, additionally test those prime parameters against the theorem.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
import sys


def check(test, *evidence):
    if not test:
        raise ArithmeticError(evidence)


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def leg(a, p):
    t = pow(a % p, (p-1)//2, p)
    return -1 if t == p-1 else t


def code(q, p):
    """A local square class; XOR is the group operation."""
    q = Fraction(q)
    check(q != 0, "zero square class")
    if p == 0:
        return int(q < 0)
    n = q.numerator * q.denominator
    par = 0
    while not n % p:
        n //= p
        par ^= 1
    if p == 2:
        return par*4 + 2*(((n-1)//2) % 2) + ((n*n-1)//8) % 2
    return par*2 + int(leg(n, p) < 0)


def image(x, A, B, p):
    coords = [x, x+A, x+B]
    if 0 in coords:
        coords[coords.index(0)] = prod(t for t in coords if t)
    check(code(prod(coords), p) == 0, "local generator is not a point", p, x)
    return 8*code(coords[0], p) + code(coords[1], p)


def span(gens):
    out = {0}
    for g in gens:
        out.update({i ^ g for i in out})
    return out


def rational_square(q):
    q = Fraction(q)
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


def code_mask(n, gens):
    return prod(s for j, s in enumerate(gens) if n >> j & 1)


def check_base():
    n = 1177*131
    A,B = 72*n,68*n
    gens = [-1,2,3,11,17,107]
    original = [(-187,107),(33,321),(1,1177)]
    data = {0: [-A], 2:[0,-A,5], 3:[-A,1-B], 11:[0,-A], 17:[0,-A], 107:[0,-A]}
    spaces = {}
    for p, xs in data.items():
        spaces[p] = span(image(x,A,B,p) for x in xs)
        check(len(spaces[p]) == (2 if p==0 else 8 if p==2 else 4), "local order",p)
    values = [code_mask(i,gens) for i in range(64)]
    actual = set()
    for i,c in enumerate(values):
        for j,d in enumerate(values):
            if all(8*code(c,p)+code(d,p) in L for p,L in spaces.items()):
                actual.add(i+64*j)
    expected = span(values.index(c) + 64*values.index(d) for c,d in original)
    check(actual == expected and len(actual)==8, "normalized Selmer space", actual, expected)
    check(all(code(c,131)==code(d,131)==0 for c,d in original), "unit classes at p0")

    x=Fraction(-1837224204,169)
    y=Fraction(2161055631840,2197)
    check(y*y == x*(x+A)*(x+B), "reference point")
    check(rational_square(x/(-51)) and rational_square((x+A)/3), "reference Kummer class")
    a,b,c,d=-187,107,33,321
    check(rational_square(Fraction(a*c,-51)) and rational_square(Fraction(b*d,3)),
          "sum of basis classes")
    ints = (2781,821,6002,13)
    check(sum(q**4 for q in ints[:3])==2*n*n*ints[3]**4 and gcd(*ints)==1,
          "integer solution", ints)

    cc,dd,ee=-187,107,-20009
    q2=(-1,1284,122)
    q3=(1,214,154)
    for coeffs,point,line in [((-B,-cc,ee),q2,(262,6,-61)),
                              ((-A,-cc,dd),q3,(-4716,17,7))]:
        check(sum(k*t*t for k,t in zip(coeffs,point))==0, "rational point on conic")
        tangent=[k*t for k,t in zip(coeffs,point)]
        check(tuple(v//gcd(*tangent) for v in tangent)==line, "tangent plane")
    for q,uvw,target,expected_residues,sign in [
            (11,(6,0,5),(Fraction(72*107*131,17),Fraction(0),Fraction(4*131,17)),(4,6),-1),
            (107,(0,60,15),(Fraction(0),Fraction(72*11*131),Fraction(-4*131)),(96,91),1)]:
        for u,t in zip(uvw,target):
            if t:
                check(u%q!=0 and (u*u*t.denominator-t.numerator)%q==0,"Hensel residue",q,u)
            else:
                check(u==0)
        i,j,k=uvw
        vals = ((262+6*i-61*k)%q,(-4716+17*i+7*j)%q)
        check(vals==expected_residues and leg(prod(vals),q)==sign,"local Hilbert sign",q,vals)
    for q in (0,2,3,17,131):
        check(code(1177,q)==0, "second class locally square",q)
    print("normalized Selmer size 8 from 4096 candidates; reference pairing (0,1,1); quartic witness verified")


def symbol_at_root(h,j,u,v,w,p):
    check(u*u-h*v*v==j*w*w, "norm",h,j)
    # These parameters always have p = 3 mod 4, so the square root is elementary.
    check(p%4==3 and leg(h,p)==leg(j,p)==1, "missing square root",p,h,j)
    r=pow(h%p,(p+1)//4,p)
    check((r*r-h)%p==0,"square root",p,h,r)
    signs = (leg(u+v*r,p),leg(u-v*r,p))
    check(signs[0] == signs[1] and signs[0] != 0,"root choice",p,h,signs)
    return signs[0]


def test_parameter(p):
    if not prime(p) or p <= 107 or p%8!=3 or any(leg(p,q)!=-1 for q in (3,11,17,107)):
        return False
    signs = [symbol_at_root(*row,p) for row in [
        (-187,1177,55,3,2), (33,1177,275,3,8), (-20009,33,88,1,29)]]
    return signs == [1,1,1]


def check_tensors():
    # Coordinates x,y,z,t in the paper. A wedge is its commutator table.
    def wedge(a,b):
        return sum(1 << (4*i+j) for i in range(4) for j in range(i)
                   if ((a>>i & b>>j) ^ (a>>j & b>>i)) & 1)
    x,y,z,t=1,2,4,8
    check(len(span([wedge(x,z^t),wedge(z,z^t),wedge(x^y,z)]))==8,
          "three independent commutator coordinates")
    print("central group has order 8 over the 64-degree sign field")


if __name__=="__main__":
    check_base()
    check_tensors()
    expected=[131,347,5843,5939,25163,27851]
    check([p for p in range(108,expected[-1]+1) if test_parameter(p)]==expected,"sample")
    print("first six inputs:", [(p,1177*p) for p in expected])
    for arg in sys.argv[1:]:
        p=int(arg)
        print(p, "passes" if test_parameter(p) else "outside this criterion")
