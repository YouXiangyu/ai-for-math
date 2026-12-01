"""Recheck the two A349576 lemmas against the published problem statement."""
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
    parser.add_argument("--statement", type=Path, required=True, help="upstream oeis-a349576.lean")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    fc = args.fc.resolve()
    statement = args.statement.read_bytes()
    normalized = statement.replace(b"\r\n", b"\n")
    if hashlib.sha256(normalized).hexdigest() != "176e526c1bd46346f32a7f8b8b553dcb94622a072fe954e3712e76ffbd3131be":
        raise SystemExit("The problem statement differs from the pinned upstream version.")
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        work = Path(scratch)
        source = work / "OMAStatements" / "S_oeis_a349576.lean"
        source.parent.mkdir()
        source.write_bytes(normalized)
        shutil.copyfile(root / "Progress.lean", work / "Progress.lean")
        packages = fc / ".lake" / "packages"
        search = [work, fc / ".lake" / "build" / "lib" / "lean"]
        search += [p / ".lake" / "build" / "lib" / "lean" for p in sorted(packages.iterdir()) if p.is_dir()]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), TMP=scratch, TEMP=scratch)
        def lean(*arguments):
            return subprocess.run([args.lean, *arguments], cwd=work, env=env, check=True)
        lean("--version")
        lean("-o", "OMAStatements/S_oeis_a349576.olean", "OMAStatements/S_oeis_a349576.lean")
        lean("Progress.lean")


if __name__ == "__main__":
    main()
