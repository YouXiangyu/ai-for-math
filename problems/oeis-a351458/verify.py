"""Recheck the A351458 lemmas against the published problem statement."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="prepared formal-conjectures checkout")
    parser.add_argument("--statement", type=Path, required=True, help="upstream oeis-a351458.lean")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    fc = args.fc.resolve()
    statement = args.statement.read_bytes()
    normalized = statement.replace(b"\r\n", b"\n")
    if hashlib.sha256(normalized).hexdigest() != "4f5ca9f974603bf431d6104c27ca924fc44649208c1fe30f732c4fbe4dbfb4c2":
        raise SystemExit("The problem statement differs from the pinned upstream version.")
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        work = Path(scratch)
        source = work / "OMAStatements" / "S_oeis_a351458.lean"
        source.parent.mkdir()
        source.write_bytes(normalized)
        shutil.copyfile(root / "Progress.lean", work / "Progress.lean")
        reduction = work / "OMAReductions" / "R_oeis_a351458_R1.lean"
        reduction.parent.mkdir()
        shutil.copyfile(root / "oeis-a351458.R1.lean", reduction)
        packages = fc / ".lake" / "packages"
        search = [work, fc / ".lake" / "build" / "lib" / "lean"]
        search += [p / ".lake" / "build" / "lib" / "lean" for p in sorted(packages.iterdir()) if p.is_dir()]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), TMP=scratch, TEMP=scratch)
        def lean(*arguments):
            return subprocess.run([args.lean, *arguments], cwd=work, env=env, check=True)
        lean("--version")
        lean("-o", "OMAStatements/S_oeis_a351458.olean", "OMAStatements/S_oeis_a351458.lean")
        lean("-o", "OMAReductions/R_oeis_a351458_R1.olean", "OMAReductions/R_oeis_a351458_R1.lean")
        lean("Progress.lean")


if __name__ == "__main__":
    main()
