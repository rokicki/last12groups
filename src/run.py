#!/usr/bin/env python3
"""Parallel GAP classifier in the format used by last11group.

run.py infile outfile [maxcosets] [maxindex] [jobs]
Set GAP to the executable and RC_MEM to the suggested per-process workspace.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

CLASSIFIER = Path(__file__).with_name("classify.g").resolve()


def classify(lines, maxcosets, maxindex, jobs, memory):
    """Return exactly one row per input line in its original position."""
    if jobs < 1:
        raise ValueError("jobs must be positive")
    if not lines:
        return []
    jobs = min(jobs, len(lines))

    def worker(i):
        part = lines[i::jobs]
        with tempfile.TemporaryDirectory(prefix="relcomp") as d:
            pin, pout = Path(d) / "in", Path(d) / "out"
            pin.write_text("\n".join(part) + "\n")
            env = dict(os.environ, RC_IN=str(pin), RC_OUT=str(pout),
                       RC_MAXCOSETS=str(maxcosets), RC_MAXINDEX=str(maxindex))
            subprocess.run([os.environ.get("GAP", "gap"), "-q", "-o", memory, str(CLASSIFIER)],
                           stdin=subprocess.DEVNULL, env=env, check=True)
            rows = pout.read_text().splitlines()
            if [row.split(" | ")[0] for row in rows] != part:
                raise RuntimeError(f"Incomplete or reordered output from GAP worker {i}")
            return rows

    result = [None] * len(lines)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for j, rows in enumerate(pool.map(worker, range(jobs))):
            result[j::jobs] = rows
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("infile", type=Path)
    cli.add_argument("outfile", type=Path)
    cli.add_argument("maxcosets", type=int, nargs="?", default=100000)
    cli.add_argument("maxindex", type=int, nargs="?", default=6)
    cli.add_argument("jobs", type=int, nargs="?", default=1)
    args = cli.parse_args()
    lines = [v.strip() for v in args.infile.read_text().splitlines() if v.strip()]
    rows = classify(lines, args.maxcosets, args.maxindex, args.jobs, os.environ.get("RC_MEM", "4g"))
    args.outfile.write_text("".join(r + "\n" for r in rows))


if __name__ == "__main__":
    main()
