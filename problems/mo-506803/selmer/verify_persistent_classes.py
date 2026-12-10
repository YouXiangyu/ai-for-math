"""Local Kummer certificates for two persistent classes at slope -137/120."""
from fractions import Fraction
from verify_semigroup import local_pair, point_image, reduce_basis

F1=(-467,1)
F2=(94849,94849)


def check(p,n,xs,ys):
    a,b=-137,120
    U,V=a*(a+b),b*(a-b)
    H=(a-b)**2-2*b*b;K,G=H+4*b*b,4*a*a-H
    A,B=n*U*K,n*V*G
    for points,target in ((xs,F1),(ys,F2)):
        image=0
        for x in points:
            image^=point_image(x,A,B,p)
        assert image==local_pair(*target,p), (p,n,points,target)
    assert local_pair(F1[0]*F2[0],F1[1]*F2[1],p)==local_pair(-G*K,H*K,p)


def main():
    q=Fraction(5,4)
    table=[
        (0,1,[0],[]),(2,1,[q],[]),(2,3,['-A'],[]),(2,5,[q],[]),(2,7,[q],[]),
        (3,1,[],[]),(3,2,[],[]),(5,1,[3],[]),(5,2,['-A'],[]),
        (7,1,[],[0,1]),(7,3,[],[0]),(17,1,[],[3]),(17,3,[],[0,'-A']),
        (137,1,[],[10]),(137,3,[],[0,'-A']),(193,1,[],[]),(193,5,[],[]),
        (257,1,[3],[]),(257,3,['-A'],[]),(467,1,[0,'-A'],[]),(94849,1,[],[0])]
    for row in table:check(*row)
    print(len(table),'place/profile cases: both Selmer classes and their target sum verified')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not use -O.')
    main()
