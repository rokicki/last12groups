#!/usr/bin/env python3
"""Verify the ledger and the exact certificates for the five classes."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "hard" / "proof"
LEAN = ROOT / "lean"
PY = [sys.executable, "-B"]


def run(*cmd, cwd=ROOT, capture=False):
    print("+", *cmd, flush=True)
    if not capture:
        subprocess.run(cmd, cwd=cwd, check=True)
        return
    proc = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def check_axioms(report):
    standard = {"propext", "Classical.choice", "Quot.sound"}
    expected = dict.fromkeys((
        "Class12.infinite", "Class12.Census.distinct_powers", "Class12.Census.infinite",
        "Class21.Census.infinite", "Class21.consistent",
    ), standard)
    for number, tables in [
        (1, ("plain", "four", "rim", "small", "high")),
        (5, ("basis", "columns", "keys", "directory", "budget", "links")),
    ]:
        native = {f"{t}_table._native.native_decide.ax_1_1" for t in tables}
        for theorem in ["infinite", "distinct_powers", "two_powers"]:
            expected[f"Last12.Class{number}.{theorem}"] = standard | native
    found = set()
    for name, axioms in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]", report):
        if name in expected:
            actual = {a.strip() for a in axioms.split(",")}
            if actual != expected[name]:
                raise RuntimeError(f"changed axiom list for {name}: {actual ^ expected[name]}")
            found.add(name)
    if found != set(expected):
        raise RuntimeError(f"missing Lean axiom reports for {set(expected) - found}")
    print(f"Checked {len(found)} Lean axiom reports for classes 1, 5, 12 and 21.")


def lean():
    check_axioms(run("lake", "build", cwd=LEAN, capture=True))


def triangular_tables():
    """Recreate the input data and generated modules outside the checkout."""
    with tempfile.TemporaryDirectory() as out:
        root = Path(out)
        dest = root / "lean"
        for name in ["crown1", "crown5"]:
            shutil.copytree(RESULTS / "search" / name, root / "hard/proof/search" / name)
        (dest / "cert").mkdir(parents=True)
        (dest / "Five").mkdir()
        (dest / "Crown").mkdir()
        for src in (LEAN / "cert").glob("*.py"):
            shutil.copyfile(src, dest / "cert" / src.name)
        shutil.copyfile(LEAN / "Crown/Tables.lean", dest / "Crown/Tables.lean")
        run(*PY, "cert/shards.py", "1", "5", cwd=dest)
        for name in ["prices1", "ends1", "orbs", "columns5"]:
            run(*PY, f"cert/{name}.py", cwd=dest)
        files = [p.relative_to(LEAN) for pattern in (
            "Crown/ReadOne.lean", "Crown/ReadFive.lean", "Crown/Packets5/Batch*.lean",
            "Five/Model??.lean", "Five/Guide??.lean", "cert/*.txt",
        ) for p in LEAN.glob(pattern)]
        for rel in files:
            if (LEAN / rel).read_bytes() != (dest / rel).read_bytes():
                raise RuntimeError(f"generated data differ in {rel}")
        print(f"All {len(files)} generated files for classes 1 and 5 match.")


def regenerate():
    triangular_tables()
    sys.path.insert(0, str(RESULTS))
    import generate_potentials
    if generate_potentials.generate().encode("utf-8") != (LEAN / "Class12/Potentials.lean").read_bytes():
        raise RuntimeError("class 12 potentials differ")
    with tempfile.TemporaryDirectory() as out:
        run(*PY, "hard/proof/generate21.py", "--out", out)
        for name in ["Table.lean", "Distances.lean"]:
            if (Path(out) / name).read_bytes() != (LEAN / "Class21" / name).read_bytes():
                raise RuntimeError(f"class 21 {name} differs")
    print("All three generated files for classes 12 and 21 match.")


def gap():
    # Some GAP versions can return zero even if a script stopped on an error.
    for folder, script, marker in [
        (ROOT / "hard/class1_quotient", "check.g", "order: 2294218080"),
        (ROOT, "hard/proof/class2.g", "Six conjugates give index 76"),
        (ROOT, "hard/proof/deficiency5.g", "PASS  U of order 3^100"),
        (ROOT, "hard/proof/quotient12.g", "LCM with the reported orders"),
    ]:
        data = run(os.environ.get("GAP", "gap"), "-q", "-T", "-r", "-b", "-A", script,
                   cwd=folder, capture=True)
        if marker not in data or re.search(r"(?im)^(?:syntax )?error\b", data):
            raise RuntimeError(f"GAP check failed in {script}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="build four Lean proofs and check eleven axiom reports")
    cli.add_argument("--sympy", action="store_true", help="also check dimension-three identities")
    cli.add_argument("--tables", action="store_true", help="regenerate Lean data in scratch space (NumPy, SciPy)")
    cli.add_argument("--gap", action="store_true", help="also run four GAP checks (requires ANUPQ)")
    args = cli.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Enable Python assertions for the certificate checks.")
    run(*PY, "src/ledger.py")
    run(*PY, "hard/proof/search/crown1/verify.py")
    run(*PY, "hard/proof/search/crown5/check.py")
    run(*PY, "hard/proof/search/pattern1/check_obstruction.py")
    for path in sorted(RESULTS.glob("check*.py")):
        if path.name == "check3common.py" and not args.sympy:
            continue
        run(*PY, str(path.relative_to(ROOT)))
    if args.tables:
        regenerate()
    if args.lean:
        lean()
    if args.gap:
        gap()
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
