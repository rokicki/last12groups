#!/usr/bin/env python3
"""Write results/summary.md for length 12, with the conventions of last11group."""
from collections import Counter
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def render(lines):
    parsed = [row.split(" | ") for row in lines]
    total = Counter(row[1] for row in parsed)
    finite = [f for f in parsed if f[1] == "FINITE"]
    top = max(int(f[2]) for f in finite)
    winners = sorted(f[0].replace(" ", ",") for f in finite if int(f[2]) == top)
    out = [
        "# Results", "",
        "Let $f(n)$ be the largest order of a finite group with a presentation of total relator length $n$.",
        "One presentation in class 2 leaves $f(12)$ open. The bound below is attained by three rows known to be finite.",
        "",
        "| n | presentations | finite | infinite | unresolved | lower bound for f(n) | attained by |",
        "|---|---|---|---|---|---|---|",
        f"| 12 | {len(lines)} | {len(finite)} | {total['INFINITE']} | {total['UNKNOWN']} | {top} | `{', '.join(winners)}` |",
        "",
        "A large quotient of an open case gives a lower bound on the order of that group if finite. "
        "It cannot be counted as a finite census verdict.",
        "",
        "[Full classification](class12.txt) | [Five classes](five.tsv) | [Census conventions](../doc/census.md) | "
        "[Lengths 1 through 11](https://github.com/rokicki/last11group/blob/main/results/summary.md)",
        "",
        "## How infiniteness was proved", "",
        "| proof | presentations |", "|---|---|",
    ]
    names = {"AB": "infinite abelianisation", "DS": "derived subgroup has infinite abelianisation",
             "GH": "Gilbert-Howie family", "WT": "weight test", "SC": "small cancellation",
             "CURV": "Curvature proofs for [class 1](../hard/proof/infinite1.md) and [class 5](../hard/proof/infinite5.md), "
                     "also [checked in Lean](../lean/README.md)",
             "LEAN": "Lean proofs for classes 12 and 21", "EQ": "equivalent presentation"}
    methods = Counter()
    for row in parsed:
        if row[1] == "INFINITE":
            parts = row[-1].split()
            key = (parts[0], int(parts[1]) if parts[0] in ("LIS", "LIS-D") else 0)
            methods[key] += 1
    for (tag, index), count in sorted(methods.items()):
        if tag == "LIS":
            name = f"subgroup of index {index} with infinite abelianisation"
        elif tag == "LIS-D":
            name = f"derived subgroup of a subgroup of index {index} with infinite abelianisation"
        else:
            name = names[tag]
        out.append(f"| {name} | {count} |")
    out.extend(["", "## Finite presentations by group order and identifier", "",
                "The table uses the first census representative for each order and GAP small-group identifier. "
                "Where no identifier is given, rows of the same order and recorded structure share a line. "
                "Such rows may represent different groups. The last column counts census presentations.", "",
                "| relators | length | order | id | structure | rows |", "|---|---|---|---|---|---|"])
    rows, counts = {}, Counter()
    for word, _, order, ident, structure, _ in finite:
        key = (int(order), ident, structure if "?" in ident else "")
        rows.setdefault(key, (word, structure))
        counts[key] += 1
    for key in sorted(rows):
        order, ident, _ = key
        word, structure = rows[key]
        out.append(f"| `{word.replace(' ', ',')}` | 12 | {order} | {ident} | {structure} | {counts[key]} |")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", nargs="?", type=int, choices=[12], default=12)
    args = parser.parse_args()
    lines = (RESULTS / "class12.txt").read_text().splitlines()
    (RESULTS / "summary.md").write_text(render(lines), encoding="utf-8")
    print("Wrote results/summary.md")
