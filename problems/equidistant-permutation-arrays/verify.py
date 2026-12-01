"""Recompile this contribution with a pinned Left to Solve setup.

Usage: python verify.py PATH_TO_FORMAL_CONJECTURES PATH_TO_OFFICIAL_REPO [--lean PATH]
The formal-conjectures clone must already contain its mathlib .olean files.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


STATEMENT_SHA = "be13f97f32705e60aa06cb7f79652f248d701d5f"
FC_REVISION = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("fc", type=Path)
    parser.add_argument("oma", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    fc, oma = args.fc.resolve(), args.oma.resolve()
    source = Path(__file__).resolve().parent
    revision = subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip()
    if revision != FC_REVISION:
        raise SystemExit(f"formal-conjectures checkout must be at {FC_REVISION}")
    statement = (oma/"statements/arxiv-2611.17855.lean").read_bytes().replace(b"\r\n", b"\n")
    blob_id = hashlib.sha1(b"blob "+str(len(statement)).encode()+b"\0"+statement).hexdigest()
    if blob_id != STATEMENT_SHA:
        raise SystemExit(f"unexpected upstream statement blob {blob_id}")
    paths = [fc/".lake/build/lib/lean", *(p/".lake/build/lib/lean" for p in (fc/".lake/packages").iterdir() if p.is_dir())]
    with tempfile.TemporaryDirectory(prefix="array-verification-", dir=source) as temporary:
        temp = Path(temporary)
        module = temp/"OMAStatements/S_arxiv_2611_17855.lean"
        module.parent.mkdir()
        module.write_bytes(statement)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [temp,*paths]))
        def check(*arguments):
            subprocess.run([args.lean,*arguments], cwd=temp, env=env, check=True)
        check("-o","OMAStatements/S_arxiv_2611_17855.olean","OMAStatements/S_arxiv_2611_17855.lean")
        for proof in sorted(source.glob("*.lean")):
            shutil.copyfile(proof,temp/proof.name)
            check(proof.name)


if __name__ == "__main__":
    run()
