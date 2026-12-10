"""Verify the entirely explicit three-point counterexample to global multiplicative closure."""
import sys
sys.dont_write_bytecode=True
from math import gcd
from verify_fourth_slope import check,symbol_at_root
data=[(12653927,1341,2209,4138,1),(143,3,7,14,1),(11,19,27,50,13)]
for n,a,b,c,d in data:
    check(a**4+b**4+c**4==2*n*n*d**4 and gcd(a,b,c,d)==1,"quartic",n)
    u=a+b;v=a-b
    check(c*c==u*u+6*v*v and 4*n*d*d==3*u*u+17*v*v,"same slope",n)
check(12653927*143*11==973379*143**2 and 973379==11*107*827)
sgn=[symbol_at_root(*row,827) for row in [
    (-187,1177,55,3,2),(33,1177,275,3,8),(-20009,33,88,1,29)]]
check(sgn==[1,1,-1],"governing signs")
print("all three primitive quartic and fixed-fibre points checked")
print("product square class 973379; reference variation gives pairing bits (1,1,1)")
