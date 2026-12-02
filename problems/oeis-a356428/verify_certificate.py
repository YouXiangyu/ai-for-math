"""Verify a greatest-prime-factor trajectory using only integer products and modular exponentiation."""
import json
from math import prod
from pathlib import Path
import sys


def check(data):
    primes={2}
    for row in data['lucas_certificates']:
        p,g,fs=row['prime'],row['base'],row['factors']
        if not (p>2 and all(q in primes for q in fs) and prod(fs)==p-1 and
                pow(g,p-1,p)==1 and all(pow(g,(p-1)//q,p)!=1 for q in set(fs))):
            raise ValueError(f'invalid Lucas certificate for {p}')
        primes.add(p)
    x=data['start'];seen=set();out=[]
    for i,row in enumerate(data['steps']):
        p,cs=row['greatest_prime'],row['cofactors'];m=prod(cs)
        if not (p in primes and all(1<=q<=p for q in cs) and x==p*m):
            raise ValueError(f'invalid greatest prime factor at index {i}')
        if p not in seen:out.append([i,x,p]);seen.add(p)
        if i==len(data['steps'])-1:
            if not 1<=m<=p:raise ValueError('the final phase is not certified')
            remaining=m
        x-=p
    if len(seen)!=data['distinct_count']:raise ValueError('incorrect record')
    return {'start':data['start'],'distinct_count':len(seen),'first_index_state_prime_per_phase':out,
            'checked_prefix_steps':len(data['steps'])-1,'terminal_same_prime_steps':remaining}

if __name__=='__main__':
    result=check(json.loads(Path(sys.argv[1]).read_text(encoding='utf8')))
    print(json.dumps(result,indent=2))
