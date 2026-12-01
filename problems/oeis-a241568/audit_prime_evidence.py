"""Independently audit a completed run of verify_prime_interval.py (requires SymPy)."""
import csv
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from sympy import fibonacci, isprime, primepi

root = Path(sys.argv[1])
meta = json.loads((root / 'checkpoint.json').read_text(encoding='utf8'))
lo, hi = meta['first'], meta['last_verified']
assert hi == meta['requested_last']
left, right = int(primepi(lo-1)), int(primepi(hi))
assert right-left == meta['all_primes']
data = root / 'remaining-prime-witnesses.csv'
with data.open('rb') as file:
    assert hashlib.file_digest(file,'sha256').hexdigest() == meta['csv_sha256']
indices = {i:int(fibonacci(i)) for i in range(60)}
first_seven = [indices[i] for i in (8,10,11,13,14,16,17)]
counts = Counter()
last = lo - 1
with data.open('r',encoding='ascii',newline='') as file:
    for row in csv.DictReader(file):
        p,i,f = (int(row[k]) for k in ('prime','fibonacci_index','fibonacci_value'))
        assert last < p <= hi and isprime(p) and f == indices[i] and 0 < 2*f < p
        assert p%24 in (1,23) and p%5 in (1,4) and p%13 in (1,3,4,9,10,12)
        assert all(pow(q,(p-1)//2,p)==1 for q in first_seven)
        assert pow(f,(p-1)//2,p)==p-1
        assert all(pow(indices[t],(p-1)//2,p)==1 for t in range(1,i))
        counts[i] += 1
        last = p
assert sum(counts.values()) == meta['new_survivors'] == meta['euler_verified_residual_witnesses']
assert dict(counts) == {int(k):v for k,v in meta['least_witness_index_frequencies'].items()}
print(json.dumps({'primepi_before_first':left,'primepi_at_last':right,'independent_prime_count':right-left,
                  'independently_audited_prime_rows':sum(counts.values()),'csv_sha256':meta['csv_sha256'],
                  'all_rows_in_order_prime_and_least_witness_confirmed':True},indent=2))
