"""Check the finite alternating tensors and the exceptional reference in IteratedFourthDescent.md."""
from itertools import product
from math import prod
import sys

sys.dont_write_bytecode = True
from verify_fourth_slope import check, span, symbol_at_root


def rank(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i in piv:
                x ^= piv[i]
            else:
                piv[i] = x
                break
    return len(piv)


def matrix(bits):
    R=[0]*5
    pos=0
    for i in range(5):
        for j in range(i+1,5):
            if (bits >> pos)&1:
                R[i] ^= 1<<j
                R[j] ^= 1<<i
            pos += 1
    return R


def coefficient_bits(z, prim):
    return sum((int(z<0) if q<0 else int(z%q==0))<<i for i,q in enumerate(prim))


def main():
    p0=131
    n0=11*107*p0
    prim=[-1,2,3,11,17,107,p0]
    W=[(-187,107),(33,321),(1,1177),(34,2*n0),(-2*n0,2)]
    W=[tuple(coefficient_bits(t,prim) for t in F) for F in W]
    pairs=[(i,j) for i in range(5) for j in range(i+1,5)]
    def wedge(a,b,i,j):
        return ((a>>i & b>>j) ^ (a>>j & b>>i)) & 1
    def delta(i,j):
        return sum((wedge(W[a][0],W[b][1],i,j)^wedge(W[b][0],W[a][1],i,j))<<k
                   for k,(a,b) in enumerate(pairs))
    images=[delta(i,j) for i in range(len(prim)) for j in range(i+1,len(prim))]
    relation=sum(1<<k for k in (0,1,4,5,6,7,8))
    check(rank(images)==9 and all((r&relation).bit_count()%2==0 for r in images),
          "commutator span")
    attainable=span(images)
    # sigma negates p0 only, tau negates -1 and 17.
    perturb=delta(6,0)^delta(6,4)
    check(perturb==1<<9, "rank-two perturbation")
    for a,b,c in product(range(2), repeat=3):
        old=a + (b<<1) + (c<<4)
        eta=a^b^c
        target=(1<<1)+(1<<4)+(1<<9)+(eta<<2)+(eta<<5)
        check(old^target in attainable,"attainability",a,b,c)
        M=matrix(target)
        check(rank(M)==4 and M[0]==M[1],"radical",a,b,c)
    # At p0=827 the fail-for-original example is independent of the preceding symbolic basis.
    p0=827
    signs=[symbol_at_root(*r,p0) for r in
           [(-187,1177,55,3,2),(33,1177,275,3,8),(-20009,33,88,1,29)]]
    check(signs==[1,1,-1], "locally soluble nonrational example", signs)
    print("21 commutator generator pairs; rank 9 of 10, with the stated sole relation")
    print("single rank-two commutator verified; all 8 possible initial forms can be repaired")
    print("n=973379 reference signs (+,+,-) and nonzero target pairing verified")


if __name__=="__main__":
    main()
