"""Exact finite checks for Nakao's quartic and the local square-class theorem.

Run with Python 3.8+ and no other packages. No optimization flags are needed.
All checks raise errors explicitly, so running with -O is also safe.
"""
from math import isqrt


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def W(r, t):
    q = r*r + r + 1
    u = q*(r+1)**2
    v = r**4 + 1
    j = 3*r**4 + 8*r**3 + 12*r**2 + 8*r + 3
    e = 2*r**4 - r**3 - r + 2
    return q*(u*t*t-v)**2 + j*t*((r+1)**2*e*t - (r*r-1)*(u*t*t+v))


def xyz(r, t):
    q = r*r+r+1
    u, v, ell = q*(r+1)**2, r**4+1, (r*r-1)*q
    x = u*t*t + (r+1)*v*t - r*v
    y = r*u*t*t - (r+1)*v*t - v
    z = (r+1)*(u*t*t-2*ell*t+v)
    return x, y, z


def check_identities():
    # Each residual has degree at most 20 in r and at most 8 in t.
    # This Cartesian grid therefore certifies polynomial identities over Q.
    for r in range(21):
        q = r*r+r+1
        for t in range(9):
            x, y, z = xyz(r, t)
            a, b, w = x+y, x-y, W(r, t)
            check(x**4 + y**4 + z**4 == 2*w*w, "quartic", r, t)
            check(r*(r*r+1)*a*a + q*(r+1)**2*b*b == (r**4+1)*z*z,
                  "conic", r, t)
            check(2*r*w == q*(z*z-b*b) - r*(x*x+y*y+z*z), "W", r, t)
    print("All three bivariate polynomial identities verified on the 21 x 9 grid.")


def grad_mod(p, r, t):
    # Taylor expansion modulo p^2 gives the two exact derivatives modulo p.
    w = W(r, t)
    return ((W(r+p, t)-w)//p % p, (W(r, t+p)-w)//p % p)


def find_simple_zero(p):
    for r in range(p):
        for t in range(p):
            if W(r, t) % p == 0 and grad_mod(p, r, t) != (0, 0):
                return r, t
    return None


def check_small_primes():
    primes = [p for p in range(2, 900)
              if all(p % d for d in range(2, isqrt(p)+1))]
    checked = 0
    for p in primes:
        if p in (2, 5, 29):
            continue
        pair = find_simple_zero(p)
        check(pair is not None, "no simple zero", p)
        r, t = pair
        dr, dt = grad_mod(p, r, t)
        check(W(r, t) % p == 0 and (dr or dt), "invalid simple zero", p, r, t)
        checked += 1
    print(f"Simple zeros verified for all {checked} primes below 900 outside 2, 5, 29.")
    for p, r, t, dr, dt in [(3, 0, 1, 2, 0), (7, 0, 2, 4, 3), (41, 3, 1, 25, 0)]:
        check(W(r, t) % p == 0 and grad_mod(p, r, t) == (dr, dt), "special", p)
    check([W(0, t) % 8 for t in (0, 2, 4, 6)] == [1, 7, 5, 3], "2-adic units")
    for p, r, t in [(3, 1, 1), (5, 1, 0), (7, 1, 0)]:
        check(pow(W(r, t), (p-1)//2, p) == p-1, "nonsquare unit", p)
    print("All special zeros and all small-prime unit examples verified.")


if __name__ == "__main__":
    check_identities()
    check_small_primes()
