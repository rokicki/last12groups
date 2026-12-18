#!/usr/bin/env python3
"""Replay the standard GAP passes for n=12 and apply hard/hard.txt.

The third pass may need tens of GiB per GAP worker. Use --deep-jobs to
control it separately. By default all archive and reference data stay intact.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import shutil
import subprocess
import sys

from run import classify

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
SOURCE = ROOT / "data" / "pres12.txt"
SEP = " | "
PASSES = [(100000, 6, "6g"), (4000000, 10, "12g"), (200000000, 12, "30g")]


def read_lines(path):
    return [x for x in path.read_text().splitlines() if x and not x.startswith("#")]


def index(rows, expected=None):
    result = {}
    for line in rows:
        columns = line.split(SEP)
        if len(columns) != 6 or columns[1] not in ("FINITE", "INFINITE", "UNKNOWN"):
            raise ValueError(f"bad row {line}")
        word = columns[0]
        if word in result:
            raise ValueError(f"duplicate result for {word}")
        result[word] = line
    if expected is not None and list(result) != expected:
        raise ValueError("the pass output does not match its input in order and content")
    return result


def compare(lines):
    ref = index(read_lines(RESULTS / "class12.txt"))
    actual = index(lines, list(ref))
    metadata = []
    differences = []
    for word, row in actual.items():
        if row == ref[word]:
            continue
        # A different GAP run can choose a different subgroup or structure name.
        a, b = row.split(SEP), ref[word].split(SEP)
        if a[1:3] != b[1:3] or ("?" not in a[3] + b[3] and a[3] != b[3]):
            differences.append((ref[word], row))
        else:
            metadata.append((ref[word], row))
    print(f"{len(differences)} classification/order/identifier differences, "
          f"{len(metadata)} other differing rows", flush=True)
    for pair in (differences + metadata)[:5]:
        print("reference", pair[0], "\nreplay   ", pair[1])
    if differences:
        raise RuntimeError("review differences against results/class12.txt")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("length", type=int, choices=[12], nargs="?", default=12)
    cli.add_argument("jobs", type=int, nargs="?", default=1)
    cli.add_argument("--deep-jobs", type=int, default=1, help="workers in the third pass")
    cli.add_argument("--enumerate", action="store_true", help="regenerate and compare the presentation list")
    cli.add_argument("--work", type=Path, default=RESULTS / "_replay", help="directory for pass files")
    cli.add_argument("--from-passes", action="store_true", help="use p1.txt, p2.txt, p3.txt in --work")
    args = cli.parse_args()
    if min(args.jobs, args.deep_jobs) < 1:
        cli.error("worker counts must be positive")
    work = args.work
    work.mkdir(exist_ok=True, parents=True)
    if args.enumerate or not SOURCE.exists():
        py = os.environ.get("PYPY") or shutil.which("pypy3") or sys.executable
        enum = Path(__file__).with_name("enumerate.py").resolve()
        raw = subprocess.check_output([py, str(enum), "12", str(args.jobs), "8"])
        if SOURCE.exists() and raw != SOURCE.read_bytes():
            raise RuntimeError("regenerated enumeration differs from data/pres12.txt")
        if not SOURCE.exists():
            SOURCE.parent.mkdir(exist_ok=True)
            SOURCE.write_bytes(raw)
        print("Enumeration matches data/pres12.txt", flush=True)
    words = read_lines(SOURCE)
    pending = words
    current = {}
    hard = index(read_lines(ROOT / "hard" / "hard.txt"))
    for i, (bound, limit, memory) in enumerate(PASSES, 1):
        path = work / f"p{i}.txt"
        jobs = args.deep_jobs if i == 3 else args.jobs
        if args.from_passes:
            rows = read_lines(path)
        else:
            print(f"Pass {i} on {len(pending)} rows with {jobs} workers", flush=True)
            rows = classify(pending, bound, limit, jobs, os.environ.get("RC_MEM", memory))
            path.write_text("".join(row + "\n" for row in rows))
        current.update(index(rows, pending))
        counts = Counter(row.split(SEP)[1] for row in rows)
        print(f"Pass {i} returned {dict(counts)}", flush=True)
        pending = [row.split(SEP)[0] for row in rows if row.split(SEP)[1] == "UNKNOWN"]
    left = set(pending) - set(hard)
    if left:
        raise RuntimeError(f"new undecided cases outside hard/hard.txt, for example {min(left)}")
    for word in pending:
        current[word] = hard[word]
    print(f"Applied {len(pending)} rows from hard/hard.txt", flush=True)
    rows = [current[word] for word in words]
    output = work / "class12-replayed.txt"
    output.write_text("".join(row + "\n" for row in rows))
    print("Replay written to", output)
    compare(rows)


if __name__ == "__main__":
    main()
