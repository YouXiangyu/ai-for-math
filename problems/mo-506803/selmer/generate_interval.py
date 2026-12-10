"""Regenerate finite H3 small-Selmer certificates on the Nakao pencil. Python 3.10+."""
import argparse
from pathlib import Path
from tempfile import NamedTemporaryFile
import gzip
import json
import os

from audit import eligible, verify
from selmer import analyse, factors, screen, slopes


def load_records(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="ascii") as stream:
            return json.load(stream)
    return json.loads(path.read_bytes())


def save_records(path, data):
    rows = [data[n] for n in sorted(data)]
    raw = ("[\n" + ",\n".join(json.dumps(row, sort_keys=True, separators=(",", ":"))
                              for row in rows) + "\n]\n").encode("ascii")
    tmp = NamedTemporaryFile(dir=path.parent, prefix=path.name + ".", delete=False)
    tmp_path = Path(tmp.name)
    try:
        with tmp:
            if path.suffix == ".gz":
                with gzip.GzipFile(filename="", fileobj=tmp, mode="wb", mtime=0) as zipped:
                    zipped.write(raw)
            else:
                tmp.write(raw)
        os.replace(tmp_path, path)
    finally:
        tmp_path.unlink(missing_ok=True)


def coefficient_place_passes(p, h, k, g, support_product):
    if support_product % p == 0:
        return True
    return (pow((-g*h) % p, (p-1)//2, p) != p-1 and
            pow((k*h) % p, (p-1)//2, p) != p-1)


def generate(upper, height, output, seed):
    target = {n for n in range(1001, upper + 1) if eligible(n)}
    records = {}
    for path in (seed, output if output.exists() else None):
        if path is None:
            continue
        for row in load_records(path):
            n = row["n"]
            if path == seed and n > upper:
                continue
            if n not in target:
                raise ValueError(("record outside the requested H3 interval", n))
            verify(row)
            records[n] = row
    pending = {n: factors(n) for n in sorted(target - records.keys())}
    last_height = 0
    for a, b in slopes(height):
        if not pending:
            break
        hgt = max(abs(a), b)
        if hgt != last_height and hgt % 250 == 0:
            save_records(output, records)
            print(f"height {hgt}: {len(records)}/{len(target)} verified", flush=True)
        last_height = hgt
        if not screen(1, a, b, ()):
            continue
        h = a*a - 2*a*b - b*b
        k, g = h + 4*b*b, 4*a*a - h
        product = h*k*g*a*b*(a+b)*(a-b)
        local = {}
        for n, primes in list(pending.items()):
            for p in primes:
                if p not in local:
                    local[p] = coefficient_place_passes(p,h,k,g,product)
                if not local[p]:
                    break
            else:
                dimension, cert = analyse(n,a,b)
                if dimension not in (2,3):
                    continue
                row = {"n": n, "a": a, "b": b,
                       "local": {str(p): [point[:2] for point in generators]
                                 for p, generators, _ in cert["local"]}}
                size, _ = verify(row)
                if size != 2**dimension:
                    raise ArithmeticError(("Selmer check disagreement", n))
                records[n] = row
                del pending[n]
    save_records(output, records)
    print(f"Verified {len(records)} of {len(target)} H3 inputs in [1001,{upper}].")
    if pending:
        print("Missing:", *sorted(pending))
    return not pending


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper", required=True, type=int)
    parser.add_argument("--height", required=True, type=int, help="inclusive coprime slope height")
    parser.add_argument("--seed", type=Path, help="optional smaller certificate archive")
    parser.add_argument("output", type=Path, help="JSON or .json.gz checkpoint, reused if present")
    args = parser.parse_args()
    if args.upper < 1001 or args.height < 2:
        parser.error("need upper >= 1001 and height >= 2")
    if not args.output.parent.is_dir():
        parser.error("the output directory must exist")
    seed = args.seed
    if seed is not None and seed.resolve() == args.output.resolve():
        seed = None
    if not generate(args.upper, args.height, args.output, seed):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
