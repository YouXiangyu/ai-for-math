"""Verify A204814 through n=1,000,000 with integer arithmetic.

Sondow, Ramanujan Primes and Bertrand's Postulate (2009), bounds
R_k < 4 k log(4 k). The exact integer checks below imply this is below
our sieve limit for every rank used when classifying candidate summands.
No floating-point convolution or probable primality test is used.
"""
from hashlib import sha256
from math import factorial, isqrt
from fractions import Fraction
import numpy as np

MAX_N = 1_000_000
SUMMAND_LIMIT = 2 * MAX_N
SIEVE_LIMIT = 4_000_000

prime = np.ones(SIEVE_LIMIT + 1, dtype=np.bool_)
prime[:2] = False
for divisor in range(2, isqrt(SIEVE_LIMIT) + 1):
    if prime[divisor]:
        prime[divisor**2::divisor] = False
pi = np.cumsum(prime, dtype=np.int32)
D = pi - pi[np.arange(SIEVE_LIMIT + 1) // 2]
max_rank = 1 + int(D[:SUMMAND_LIMIT].max())
# Positivity of the remaining exponential series terms makes this exact.
exp13_lower = sum(Fraction(13**j, factorial(j)) for j in range(31))
assert 4 * max_rank < exp13_lower
assert 4 * max_rank * 13 < SIEVE_LIMIT
# For every rank k <= max_rank and all x beyond SIEVE_LIMIT, D(x) >= k.
# Test the gap at p-1 and every remaining x in [p,SIEVE_LIMIT] for the
# exact rank k=D(p-1)+1. This works for ALL p and also implies primality.
suffix = np.minimum.accumulate(D[::-1])[::-1]
ram = np.zeros(SUMMAND_LIMIT + 1, dtype=np.bool_)
ram[1:] = D[:SUMMAND_LIMIT] < suffix[1:SUMMAND_LIMIT+1]
assert np.all(prime[:SUMMAND_LIMIT+1][ram])
ram_primes = np.flatnonzero(ram)

# Verify every index by producing its first Ramanujan summand. Stop
# considering p for an unresolved n as soon as p>n (unordered pairs).
witness = np.zeros(MAX_N+1, dtype=np.int32)
unresolved = np.arange(1, MAX_N+1, dtype=np.int32)
for p in ram_primes:
    unfinished = unresolved[unresolved >= p]
    if not len(unfinished):
        break
    hits = ram[2 * unfinished - p]
    witness[unfinished[hits]] = p
    unresolved = unfinished[~hits]

with_rep = np.flatnonzero(witness)
assert np.all(ram[witness[with_rep]])
assert np.all(witness[with_rep] <= with_rep)
assert np.all(ram[2 * with_rep - witness[with_rep]])
zeros = np.flatnonzero(witness[1:]==0)+1
assert np.all(zeros<=10_000)
for n in zeros:
    domain = ram_primes[ram_primes<=n]
    assert not np.any(ram[2*n-domain])
print('sieve_limit', SIEVE_LIMIT, 'max_rank', max_rank, '4*13*max_rank',4*13*max_rank)
print('ramanujan_primes_up_to', SUMMAND_LIMIT, len(ram_primes))
print('total_indices', MAX_N, 'represented', len(with_rep), 'zeros', len(zeros), 'largest_zero', zeros[-1])
print('post_10000_represented', len(with_rep[with_rep>10000]), 'of', MAX_N-10000)
print('largest_first_summand', witness.max(), 'witness_table_sha256_int32_le', sha256(witness.astype('<i4').tobytes()).hexdigest())
print('n_equals_10001', witness[10001],20002-witness[10001], 'n_equals_1000000',witness[MAX_N],2*MAX_N-witness[MAX_N])
