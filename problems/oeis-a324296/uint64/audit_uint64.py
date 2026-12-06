"""Independent standard-library audit of the fixed-exponent search.

--quick tests a direct million-base reference and overlap boundaries.
--full redoes the entire uint64 search, with a different partition and
opposite direction of joining prefixes and suffixes.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
from time import monotonic

LIMIT = (1 << 64) - 1
REPEAT = re.compile(r'([0-9])\1')


def first_hit(value, kmax):
    for k in range(1, kmax + 1):
        if REPEAT.search(str(value ** k)):
            return k
    return 0


def prefix_witness(p, kmax):
    for k in range(1, kmax + 1):
        s = str(p ** k)
        hit = REPEAT.search(s)
        if hit is None:
            continue
        t = str((p + 1) ** k - 1)
        if len(s) == len(t) and s[:hit.end()] == t[:hit.end()]:
            return k
    return 0


def suffix_witness(value, d, kmax):
    modulus = 10 ** d
    for k in range(1, kmax + 1):
        if REPEAT.search(str(pow(value, k, modulus)).zfill(d)):
            return k
    return 0


def exhaustive(kmax, pd, sd, maximum):
    histogram = Counter()
    missed = []

    def verify(m):
        if m >= 2:
            e = first_hit(m, kmax)
            histogram[e] += 1
            if e == 0:
                missed.append(m)

    start = monotonic()
    prefixes = [0]
    for d in range(1, pd + 1):
        survivors = []
        for p in prefixes:
            for a in range(10*p + (d == 1), 10*p + 10):
                if not prefix_witness(a, kmax):
                    verify(a)
                    survivors.append(a)
        prefixes = survivors
        print('P', d, len(prefixes), round(monotonic()-start, 2), flush=True)
    suffixes = list(range(10))
    for d in range(2, sd + 1):
        previous = 10 ** (d - 1)
        suffixes = [val for digit in range(10) for s in suffixes
                    if not suffix_witness((val := digit*previous+s), d, kmax)]
        print('S', d, len(suffixes), round(monotonic()-start, 2), flush=True)

    for length in range(pd + 1, len(str(maximum)) + 1):
        shift = 10 ** (length - pd)
        overlap = 10 ** sd // shift
        assert overlap > 0
        by_suffix = defaultdict(list)
        for p in prefixes:
            by_suffix[p % overlap].append(p)
        before = sum(histogram.values())
        for s in suffixes:
            join_key, tail = divmod(s, shift)
            for p in by_suffix.get(join_key, ()):
                m = p*shift + tail
                if m > maximum:
                    break
                verify(m)
        print('L', length, sum(histogram.values())-before,
              round(monotonic()-start, 2), flush=True)
    print('maximum', maximum, 'exponent', kmax, 'exact', sum(histogram.values()),
          'missed', missed, 'histogram', sorted(histogram.items()), flush=True)
    return histogram, missed


def quick(binary):
    for kmax in (15, 16):
        h, missed = exhaustive(kmax, 4, 3, 1000000)
        direct = [m for m in range(2, 1000001) if first_hit(m, kmax) == 0]
        assert missed == direct == ([2] if kmax == 15 else [])
        if binary:
            raw = subprocess.check_output([str(binary.resolve()),str(kmax),'4','3','1000000'],text=True)
            items = re.search(r'hits among explicit checks(.*)',raw).group(1).split()
            counts = {int(key):int(val) for key,val in (item.split(':') for item in items)}
            assert all(counts[k]==h[k] for k in range(1,kmax+1))
            assert re.findall(r'NO_HIT (\d+)',raw)==[str(m) for m in missed]
    windows = [10**6, 10**10, 10**13, 10**14, 10**18, 10**19, LIMIT]
    count = 0
    for mid in windows:
        for m in range(mid-100, min(mid+100,LIMIT)+1):
            digits = str(m)
            k = first_hit(m, 15)
            assert k and REPEAT.search(str(m**k))
            for pd,sd in [(4,3),(6,4),(10,6),(13,10),(14,10)]:
                if not pd < len(digits) <= pd+sd:
                    continue
                p = int(digits[:pd])
                s = int(digits[-sd:])
                tail=len(digits)-pd
                shift=10**tail
                assert p % (10**(sd-tail)) == s // shift
                assert p*shift+s%shift == m
                a=prefix_witness(p,15)
                b=suffix_witness(s,sd,15)
                if a: assert REPEAT.search(str(m**a))
                if b: assert REPEAT.search(str(m**b))
            count += 1
    print('direct windows',count,'passed; only 2 misses K=15 up to one million')


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--quick',action='store_true')
    mode.add_argument('--full',action='store_true')
    parser.add_argument('--binary',type=Path,help='optional C++ executable to cross-check in quick mode')
    args=parser.parse_args()
    if args.quick: quick(args.binary)
    else:
        hist, misses=exhaustive(16,14,10,LIMIT)
        assert not misses
