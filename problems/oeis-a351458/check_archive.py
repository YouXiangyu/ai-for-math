"""Check A351458 on Flammenkamp's pinned archive, using the recorded factorizations."""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
from math import prod
from pathlib import Path


ARCHIVE_SHA256 = "acd1e1e65ff070ef74c5a4ca1ee261c00eb9dc90e614ff1f25943f6e5a47bc4f"
SMALL_PRIMES = (2, 3, 5, 7, 11)


def read_factorization(field):
    factors = []
    for term in field.split(".") if field else []:
        base, _, power = term.partition("^")
        factors.append((base, int(power or "1")))
    return factors


def small_valuations(factors):
    values = dict.fromkeys(SMALL_PRIMES, 0)
    for base, exponent in factors:
        if base.startswith("M"):
            power = int(base[1:])
            if power > 4:
                continue
            small = 2**power - 1
        else:
            small = int(base)
        if small in values:
            values[small] = exponent
    return values


def input_modulo(factors, modulus):
    residue = 1
    for base, exponent in factors:
        if base.startswith("M"):
            prime_residue = pow(2, int(base[1:]), modulus) - 1
        else:
            prime_residue = int(base) % modulus
        residue = residue * pow(prime_residue, exponent, modulus) % modulus
    return residue


def sigma_power(p, exponent):
    return (p**(exponent + 1) - 1) // (p - 1)


def check_record(index, factors):
    valuations = small_valuations(factors)
    prefix = 1
    residual_index = index
    lhs = True
    sigma_ratio = Fraction(1)
    for p in SMALL_PRIMES:
        exponent = 0
        while residual_index % p == 0:
            exponent += 1
            residual_index //= p
        if exponent:
            valuation = valuations[p]
            digit = input_modulo(factors, prefix*p) // prefix
            lhs = lhs and digit >= valuation + exponent
            sigma_ratio *= Fraction(sigma_power(p, valuation + exponent), sigma_power(p, valuation))
        prefix *= p
    if residual_index != 1:
        raise ValueError("unexpected multiplier outside the pinned archive")
    return lhs, sigma_ratio.denominator == 1


def verify_index(index, factors):
    if any(base.startswith("M") for base, _ in factors):
        if len(factors) != 2 or index != 2:
            raise ValueError("unrecognized symbolic factorization")
        first, second = factors
        if first[0] != "2" or second != ("M" + str(first[1] + 1), 1):
            raise ValueError("invalid Euclid-Euler factorization")
        return
    n = prod(int(base)**e for base, e in factors)
    divisor_sum = prod(sigma_power(int(base), e) for base, e in factors)
    if divisor_sum != index*n:
        raise ValueError("stored index does not agree with supplied factorization")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Flammenkamp's mpn.gz archived 2022-12-31")
    data = parser.parse_args().archive.read_bytes()
    if sha256(data).hexdigest() != ARCHIVE_SHA256:
        raise SystemExit("archive differs from the pinned input")
    counts = Counter()
    for record in gzip.decompress(data).decode("latin1").splitlines():
        fields = record.split("|")
        index = ord(fields[0]) - ord("a") + 1
        factors = read_factorization(fields[6])
        verify_index(index, factors)
        lhs, rhs = check_record(index, factors)
        counts[index, lhs, rhs] += 1
        if lhs != rhs:
            print("counterexample in record", fields[0], fields[1], fields[6])
    print("index  both true  both false  differ")
    for index in sorted({k[0] for k in counts}):
        print(f"{index:5}  {counts[index, True, True]:9}  {counts[index, False, False]:10}  "
              f"{counts[index, True, False] + counts[index, False, True]:6}")
    print("total", counts.total())


if __name__ == "__main__":
    main()
