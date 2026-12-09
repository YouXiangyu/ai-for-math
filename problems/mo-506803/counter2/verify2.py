from ast import literal_eval
from pathlib import Path
from math import gcd
if not __debug__:
    raise RuntimeError('Use Python without -O for the exact checks.')
p=Path('.')
out=Path('../counter/Eligibility.lean').read_text(encoding='utf8').split('/- Computed range')[0].replace('NakaoEligibility','NakaoReverse')
for f in sorted(p.glob('evidence-*.txt')):
    n,H,K,i,(row,(x,y),curve)=literal_eval(f.read_text(encoding='ascii'))
    if n==1193: continue
    m,a,b,c,d=row
    assert n==m and d>0 and gcd(a,b,c,d)==1 and a**4+b**4+c**4==2*n*n*d**4
    print(n,a,b,c,d,H,K,curve[5:7],(x,y))
    out+=f"""
theorem case_{n} : InH3 {n} ∧
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4 = 2*({n} : ℤ)^2*D^4 := by
  exact ⟨(test_iff _).mp (by decide +kernel), {a}, {b}, {c}, {d}, by decide, by decide +kernel⟩
"""
Path('Reverse.lean').write_text(out+'\nend NakaoReverse\n',encoding='utf8')
