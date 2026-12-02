"""Exact arithmetic regressions for A306540 (standard-library Python)."""

def marked(n):
    return (str(n)+'00').startswith(('99','100'))

assert 101**232 > 10*100**232 and 100**232 > 10*99**232
assert 10*101**230 < 99*100**230
assert marked(1) and marked(10)
hits=[k for k in range(1,232) if marked(101**k)]
assert hits == [231]
print('1 and 10 have least exponent 1; 101 has least exponent 231.')
print('Leading digits at 230 and 231:', str(101**230)[:15], str(101**231)[:15])
