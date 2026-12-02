"""Compile the chord-count certificates sequentially using an existing Mathlib checkout."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


# Audit both injections and the final unconditional formula against the original dart count.
AUDIT = (
    "A006415.ChordProof.mapCount_eq_card_rootedClasses",
    "A006415.ChordProof.red_root_ratio",
    "A006415.Audit.contour_cut_iff",
    "A006415.Audit.splitSafe_iff_chordConnected",
    "A006415.SixSlots.red_geometry",
    "A006415.SixSlots.diagonals_verified",
    "A006415.SixSlots.histogram_verified",
    "A006415.SixSlots.redRooted_irvine",
    "A006415.SixSlots.weightedSupport_irvine",
    "A006415.Audit.valid_root_index",
    "A006415.Audit.valid_blue_planar",
    "A006415.ChordProof.redClassEquivDiagram",
    "A006415.ChordProof.face_card_project",
    "A006415.irvine_iff_contour_support",
    "A006415.ChordProof.toWeight_injective",
    "A006415.SixSlots.expandedDiagram_injective",
    "A006415.irvine_conjecture",
    "A006415.mapCount_formula",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="formal-conjectures with built Mathlib")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        parser.error("Lean not found; supply --lean or put it on PATH")
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    source = Path(__file__).resolve().parent
    fc = args.fc.resolve()
    packages = fc / ".lake" / "packages"
    files = {"MapCount": source.parent / "MapCount.lean"}
    if (source / "MapCount.lean").exists():
        raise SystemExit("Local copy would shadow the original MapCount.lean")
    files.update({p.stem: p for p in sorted(source.glob("*.lean"))})
    dependencies = {}
    for name, path in files.items():
        imports = re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf-8-sig"), re.M)
        dependencies[name] = [dep for dep in imports if dep in files]

    with tempfile.TemporaryDirectory(prefix="chord-check-", dir=source) as tmp:
        work = Path(tmp)
        paths = [work]
        paths.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1",
                   TMP=tmp, TEMP=tmp, TMPDIR=tmp)
        for name in TopologicalSorter(dependencies).static_order():
            shutil.copyfile(files[name], work / (name + ".lean"))
            print(f"Checking {name}", flush=True)
            subprocess.run([lean, "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
        audit = [f"import {name}" for name in files] + [f"#print axioms {decl}" for decl in AUDIT]
        (work / "CheckAxioms.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
        report = subprocess.check_output([lean, "CheckAxioms.lean"], cwd=work, env=env,
                                         encoding="utf-8", stderr=subprocess.STDOUT)
        for decl in AUDIT:
            match = re.search(r"'" + re.escape(decl) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
            if not match:
                raise SystemExit(f"Missing axiom report for {decl}: {report}")
            used = {name.strip() for name in (match[1] or "").split(",") if name.strip()}
            if used - STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axioms for {decl}: {used - STANDARD_AXIOMS}")
        print(report.rstrip())


if __name__ == "__main__":
    main()
