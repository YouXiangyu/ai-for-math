"""Independently count selected Goldbach partitions by an odd-only boolean sieve."""
from math import isqrt
import numpy as np

targets = {68332263:577210,68332264:448637,68332265:450747,134217728:525236}
limit = max(targets)
prime = np.ones(limit, dtype=np.bool_)
prime[0]=False
for p in range(3,isqrt(2*limit-1)+1,2):
    if prime[p//2]:prime[(p*p)//2::p]=False
for k,expected in targets.items():
    stop=(k-1)//2+1
    total=0
    for left in range(1,stop,1_000_000):
        right=min(stop,left+1_000_000)
        total+=int(np.count_nonzero(prime[left:right] & prime[k-right:k-left][::-1]))
    assert total==expected
    print(k,total)
