"""Read-only validation of the integer witnesses. Requires Python 3.9+."""
from ast import literal_eval
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def eligible(n):
    if n <= 1000 or gcd(n, 290) != 1:
        return False
    if any(n % (p * p) == 0 for p in range(2, isqrt(n) + 1)):
        return False
    return all(isqrt(n - 3 * a * a) ** 2 != n - 3 * a * a
               for a in range(isqrt(n // 3) + 1))


def require(cond, diagnostic):
    if not cond:
        raise ArithmeticError(diagnostic)


def verify(row):
    n, a, b, c, d = row
    require(eligible(n), ("H3", row))
    require(d > 0 and gcd(a, b, c, d) == 1, ("primitive", row))
    require(a**4 + b**4 + c**4 == 2 * n**2 * d**4, ("equation", row))
    even = [x for x in (a, b, c) if x % 2 == 0]
    require(d % 2 == 1 and len(even) == 1 and (even[0] + 1 - n) % 4 == 0,
            ("2-adic congruence", row))


def main():
    first = ROOT / "counter"
    second = ROOT / "counter2"
    known, hits, reverse = set(), set(), set()
    for path in [first / "nakao.txt", *sorted(first.glob("hits-*.txt"))]:
        for line in path.read_text(encoding="ascii").splitlines():
            row = tuple(map(int, line.split()))
            verify(row)
            (known if path.name == "nakao.txt" else hits).add(row[0])
    for path in sorted(second.glob("evidence-*.txt")):
        n, _, _, _, (row, _, _) = literal_eval(path.read_text(encoding="ascii"))
        require(n == row[0], ("label", n, row))
        verify(row)
        reverse.add(n)

    sample = known | hits | reverse
    search = (hits | reverse) - known
    interval = {n for n in range(1001, 1201) if eligible(n)}
    counts = (len(known), len(search), len(sample), len(interval), len(sample & interval))
    require(counts == (8, 19, 27, 38, 23), ("counts", counts))
    print("First two rounds (public, search, total, eligible in range, covered):", counts)
    elliptic_points = [
        (1077, 53347632166704569, 19951725043411157,
         6828178854346832, 1373668736913171),
        (1151, 495394103300299489671, 359112339561151825750,
         276825610300094243587, 13293019390032218681),
        (1187, 14181243078833089615711114174562682561031,
         1714081485182340418892513728638875547351,
         34427344541927628193480931294220350520482,
         846258433228003925543317570387363468033),
        (154187, 2781, 821, 6002, 13),
    ]
    for row in elliptic_points:
        verify(row)
    all_records = sample | {row[0] for row in elliptic_points}
    require(len(interval & all_records) == 26, "updated interval coverage")
    print("Interval covered by all witness sets:", len(interval & all_records), "of", len(interval))
    print("Missing integer coordinates in 1001..1200:", sorted(interval - all_records))
    # Additional illustrations from the notes, outside the two search tables.
    verify((28163, 87, 103, 194, 1))
    verify((23437, 7, 307, 532, 3))
    require(22**2 == 7*(9**2+1)-10*9 and 473 == 5*(9**2+1)+7*9, "printed pair")
    require(9**4+22**4+1 == 2*347**2 != 2*473**2, "sign")
    print("Both illustrative points and the auxiliary sign check passed.")


if __name__ == "__main__":
    main()
