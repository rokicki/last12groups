#!/usr/bin/env python3
"""Verify the ledger and the exact certificates for the five classes."""
import argparse
import os
from pathlib import Path
import re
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


def lean():
    report = run("lake", "build", cwd=LEAN, capture=True)
    expected = {"Class12.infinite", "Class12.Census.distinct_powers", "Class12.Census.infinite",
                "Class21.Census.infinite", "Class21.consistent"}
    found = set()
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
        if name in expected:
            if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(f"unexpected axiom in {name}: {axioms}")
            found.add(name)
    if found != expected:
        raise RuntimeError(f"missing Lean axiom reports for {expected - found}")


def regenerate():
    sys.path.insert(0, str(RESULTS))
    import generate_potentials
    if generate_potentials.generate().encode("utf-8") != (LEAN / "Class12/Potentials.lean").read_bytes():
        raise RuntimeError("class 12 potentials differ")
    with tempfile.TemporaryDirectory() as out:
        run(*PY, "hard/proof/generate21.py", "--out", out)
        for name in ["Table.lean", "Distances.lean"]:
            if (Path(out) / name).read_bytes() != (LEAN / "Class21" / name).read_bytes():
                raise RuntimeError(f"class 21 {name} differs")
    print("All three generated Lean files match.")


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
    cli.add_argument("--lean", action="store_true", help="build Lean proofs and check five axiom reports")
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
