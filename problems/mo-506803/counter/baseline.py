"""Rebuild the Nakao subset, retaining the shortest D for each relevant row."""
from math import gcd, isqrt
import re
from urllib.request import urlopen
from pathlib import Path

URL = "https://www.kaynet.or.jp/~kay/misc/de46-to1000.html"

def is_h3(n):
    if n <= 1000 or gcd(n,290) != 1: return False
    if any(n % (p*p) == 0 for p in range(2,isqrt(n)+1)): return False
    return all(isqrt(n-3*p*p)**2 != n-3*p*p for p in range(isqrt(n//3)+1))

def check(n,a,b,c,d):
    assert is_h3(n) and gcd(a,b,c,d) == 1 and d > 0
    assert a**4+b**4+c**4 == 2*n*n*d**4

if __name__=='__main__':
    src=urlopen(URL, timeout=25).read().decode('ascii','ignore')
    rows={}; seen=set()
    for raw in re.findall(r'(\d+)\^4\+(\d+)\^4\+(\d+)\^4=(\d+)\*(\d+)\^4',src):
        a,b,c,k,d=map(int,raw)
        n=isqrt(k//2)
        if n<=1000 or 2*n*n!=k: continue
        seen.add(n)
        if is_h3(n) and (n not in rows or rows[n][3]>d):
            check(n,a,b,c,d)
            rows[n]=a,b,c,d
    print('all parsed n>1000',sorted(seen))
    print('existing H3 (n, D digits)',[(n,len(str(rows[n][3]))) for n in sorted(rows)])
    print('gaps', [n for n in range(1001,1151) if is_h3(n) and n not in rows])
    Path('nakao.txt').write_text(''.join(' '.join(map(str,(n,*rows[n])))+'\n' for n in sorted(rows)), encoding='ascii')
