"""Verify Sun's A241568(i) on a prime interval using the certified character sieve.

Examples:
  python verify_prime_interval.py 3000000000 10000000000 --out results
The interval is inclusive. Output uses one row per prime that survives both sieves.
A checkpoint is replaced only after an entire segment and its CSV rows are flushed.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import time

BASE_MOD = 1560
SEGMENT_WIDTH = BASE_MOD * 4096
INDICES = (8, 10, 11, 13, 14, 16, 17)


def jacobi(a, b):
    """Euclidean quadratic reciprocity, for a nonnegative numerator and odd b>0."""
    assert a >= 0 and b > 0 and b % 2 == 1
    a %= b
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                sign = -sign
        if a % 4 == 3 and b % 4 == 3:
            sign = -sign
        a, b = b % a, a
    return sign if b == 1 else 0


def primes_through(n):
    marks = bytearray([1]) * (n + 1)
    marks[:2] = bytes(2)
    for q in range(2, isqrt(n) + 1):
        if marks[q]:
            marks[q*q::q] = bytes((n - q*q) // q + 1)
    return [q for q in range(3, n + 1, 2) if marks[q]]


def odd_prime_segment(lo, hi, base):
    first = lo | 1
    size = max(0, (hi - first) // 2 + 1)
    marks = bytearray([1]) * size
    for q in base:
        if q*q > hi:
            break
        start = max(q*q, (first + q - 1) // q * q)
        if start % 2 == 0:
            start += q
        offset = (start - first) // 2
        if offset < size:
            marks[offset::q] = bytes((size - 1 - offset) // q + 1)
    return first, marks


def verify(lo, hi, directory):
    if not 3194 < lo <= hi:
        raise ValueError('require 3194 < first <= last')
    directory.mkdir(parents=True, exist_ok=False)
    base = primes_through(isqrt(hi))
    fib = [0, 1]
    while 2*fib[-1] <= hi:
        fib.append(fib[-1] + fib[-2])
    factors = [fib[i] for i in INDICES]
    old = [r for r in range(BASE_MOD) if r%24 in (1,23) and r%5 in (1,4)
           and r%13 in (1,3,4,9,10,12)]
    assert old == [r for r in range(BASE_MOD) if gcd(r, BASE_MOD) == 1 and
                   all(jacobi(q,r) == 1 for q in (2,3,5,13))]
    tables = {a: [(q, bytes(jacobi(v, q) == (-1 if a == 3 and q%4 == 3 else 1)
                            for v in range(q))) for q in factors] for a in (1,3)}
    counts = Counter()
    histogram = Counter()
    prefix = []
    begin = time.monotonic()
    digest = sha256()
    outfile = directory / 'remaining-prime-witnesses.csv'
    head = b'prime,fibonacci_index,fibonacci_value\n'
    with outfile.open('wb') as file:
        file.write(head)
        digest.update(head)
        for block, start in enumerate(range(lo, hi+1, SEGMENT_WIDTH), 1):
            end = min(start + SEGMENT_WIDTH - 1, hi)
            first, marks = odd_prime_segment(start, end, base)
            counts['all_primes'] += marks.count(1)
            survivors = []
            for residue in old:
                p0 = start + (residue-start)%BASE_MOD
                mask = marks[(p0-first)//2::BASE_MOD//2]
                counts['old_survivors'] += mask.count(1)
                checks = tables[residue%4]
                for j, prime in enumerate(mask):
                    if not prime:
                        continue
                    p = p0 + j*BASE_MOD
                    if all(table[p%q] for q,table in checks):
                        survivors.append(p)
            for p in sorted(survivors):
                counts['new_survivors'] += 1
                if not all(pow(q,(p-1)//2,p) == 1 for q in factors):
                    raise AssertionError(f'fixed-character discrepancy at {p}')
                answer = next(((i,f) for i,f in enumerate(fib) if 0 < 2*f < p and jacobi(f,p) == -1), None)
                if answer is None:
                    raise AssertionError(f'no eligible Fibonacci nonresidue at {p}')
                i, f = answer
                if pow(f,(p-1)//2,p) != p-1:
                    raise AssertionError(f'failed Euler witness at {p}')
                row = f'{p},{i},{f}\n'.encode('ascii')
                file.write(row)
                digest.update(row)
                histogram[i] += 1
                if len(prefix) < 5:
                    prefix.append([p,i,f])
            file.flush()
            stats = {'first':lo, 'last_verified':end, 'requested_last':hi, 'segments':block,
                     **counts, 'resolved_by_old_classes':counts['all_primes']-counts['old_survivors'],
                     'resolved_by_seven_characters':counts['old_survivors']-counts['new_survivors'],
                     'euler_verified_residual_witnesses':sum(histogram.values()),
                     'least_witness_index_frequencies':dict(sorted(histogram.items())),
                     'first_residual_examples':prefix, 'csv_sha256':digest.hexdigest(),
                     'seconds':round(time.monotonic()-begin,3)}
            tmp = directory / 'checkpoint.json.tmp'
            tmp.write_text(json.dumps(stats,indent=2)+'\n',encoding='utf-8')
            for attempt in range(20):
                try:
                    tmp.replace(directory / 'checkpoint.json')
                    break
                except PermissionError:
                    if attempt == 19:
                        raise
                    time.sleep(0.1)
            if block%100==0 or end==hi:
                print(end, counts['all_primes'], counts['new_survivors'], stats['seconds'], flush=True)


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('first',type=int)
    cli.add_argument('last',type=int)
    cli.add_argument('--out',type=Path,required=True)
    args=cli.parse_args()
    verify(args.first,args.last,args.out)
