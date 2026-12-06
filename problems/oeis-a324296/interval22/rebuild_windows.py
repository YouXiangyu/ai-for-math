"""Regenerate A324296's 22-power interval certificate from arithmetic alone.

Usage: python rebuild_windows.py CHECKED_SOURCE.lean NEW_OUTPUT.lean
Uses the universal Lean lemmas from CHECKED_SOURCE.lean as a template.
"""
from math import isqrt
from pathlib import Path
import argparse
import hashlib
import sys


def integer_root(number, exponent):
    """Floor of the positive real exponent-th root."""
    if exponent == 1:
        return number
    if exponent == 2:
        return isqrt(number)
    root = 1 << ((number.bit_length() + exponent - 1) // exponent)
    while True:
        updated = ((exponent - 1) * root + number // root**(exponent - 1)) // exponent
        if updated >= root:
            return root
        root = updated


def position(number):
    """Units-based position of the right digit of the leftmost repeated pair."""
    digits = str(number)
    for index in range(1, len(digits)):
        if digits[index - 1] == digits[index]:
            return len(digits) - 1 - index
    return None


def next_window(left, left_scale):
    scale = left_scale + 2
    while True:
        start = left * 10**(scale - left_scale)
        furthest = start
        witness = None
        for k in range(1, 23):
            value = start**k
            index = position(value)
            if index is None:
                continue
            divisor = 10**index
            endpoint = integer_root((value // divisor + 1) * divisor, k)
            if endpoint > furthest:
                furthest = endpoint
                witness = (k, index)
        if witness is not None:
            break
        scale += 4
    k, index = witness
    furthest = min(furthest, 10**(scale + 1))
    rounding = 10**max(0, len(str(furthest - start)) - 2)
    end = furthest // rounding * rounding
    if end <= start:
        end = furthest
    right, right_scale = end, scale
    while right_scale and right % 10 == 0:
        right //= 10
        right_scale -= 1
    shared = max(left_scale, right_scale)
    start = left * 10**(shared - left_scale)
    end = right * 10**(shared - right_scale)
    index -= k * (scale - shared)
    assert index >= 0
    quotient = start**k // 10**index
    assert quotient >= 10 and quotient % 10 == quotient // 10 % 10
    assert (end**k - 1) // 10**index == quotient

    power = 10**(index // k + 1)
    multiple = (end - 1) // power
    short = None
    if start <= multiple * power:
        assert (start - 1) // power + 1 == multiple
        base = multiple // 10 if multiple % 10 == 0 else multiple
        assert base % 10 != 0
        if base >= 2:
            for short_k in range(1, 23):
                short_i = position(base**short_k)
                if short_i is not None:
                    short = (short_k, short_i)
                    break
            assert short is not None, base
    return (left, left_scale, right, right_scale, k, index, short)


def encode(row):
    a, d, b, f, k, index, short = row
    jump = b - a * 10**f // 10**d
    offset = (max(d, f) + 1) * k - index
    j, u = short or (1, 0)
    assert 0 <= f < 128 and 0 <= jump < 128 and 0 <= offset < 128
    assert 1 <= k <= 22 and 1 <= j <= 22 and 0 <= u < 128
    return f + (jump << 7) + ((k - 1) << 14) + (offset << 19) + ((j - 1) << 26) + (u << 31)


def regenerate(template):
    start = template.index('private theorem c0 :')
    end = template.index('end Window22', start)
    prefix = template[:start].rstrip('\n')
    suffix = template[end:]
    rows = []
    a, d = 1, 0
    while (a, d) != (10, 0):
        row = next_window(a, d)
        rows.append(row)
        a, d = row[2:4]
    lines = []
    for cursor in range(0, len(rows), 64):
        chunk = rows[cursor:cursor + 64]
        a, d = chunk[0][:2]
        b, f = chunk[-1][2:4]
        word = sum(encode(row) << (38 * j) for j, row in enumerate(chunk))
        lines.append(f'private theorem c{cursor // 64} : coverFrom {b} {f} → coverFrom {a} {d} :=\n'
                     f'  word {len(chunk)} {word:#x} (by decide +kernel)')
    chunks = len(lines)
    lines.append('private theorem whole : coverFrom 1 0 := by')
    for end_index in range(chunks, 0, -24):
        begin = max(0, end_index - 24)
        proof = 'endCase' if end_index == chunks else f's{end_index}'
        for j in reversed(range(begin, end_index)):
            proof = f'c{j} ({proof})'
        lines.append(f'  have s{begin} := {proof}')
    lines.append('  exact s0\n\ntheorem bounded : ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 22 ∧ HasRepeat (m^k) := conclude whole')
    print(f'windows={len(rows)} blocks={chunks} short_integer_hits={sum(row[-1] is not None for row in rows)}')
    return prefix + '\n\n' + '\n'.join(lines) + '\n' + suffix


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('template', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    text = regenerate(args.template.read_text(encoding='utf-8-sig'))
    with args.output.open('xb') as out:
        data = text.encode('utf-8')
        if b'\r\n' in args.template.read_bytes():
            data = data.replace(b'\n', b'\r\n')
        out.write(data)
    print('SHA-256', hashlib.sha256(data).hexdigest())
