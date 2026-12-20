#!/usr/bin/env python3
"""Apply audited changes to the historical length-12 ledger, preserving line IDs."""
import argparse
import hashlib
from collections import Counter
from pathlib import Path

from summarize import render

ROOT = Path(__file__).resolve().parents[1]
DIGESTS = {
    "pres12.txt": "12cfe6b3e9e35074b8068d93ed1b8031e58273dfc59107cd0faf2ae958c60b2b",
    "class12-original.txt": "1102dd92441464a7e2a6bb929efd21f73ae598e881d9409a5fbc062a2da13b27",
}
# Stable one-based row, class from hard/left.txt, exact canonical presentation.
FIVE = {
    2882:  (1, "aaa ababbbaBB"),
    2884:  (2, "aaa ababbbbaB"),
    2895:  (5, "aaa abaBBaBBB"),
    3758:  (21, "aaaa ababABBB"),
    27477: (12, "aaa abb acbccc"),
    27490: (5, "aaa abb acBCCC"),
    34884: (5, "aaa abbc aBCbC"),
    34888: (5, "aaa abbc aBCCb"),
}
# Keep the original method codes even when a later formalization is available.
RESOLVED = {
    2882: ("Last12.Class1.infinite", "lean/Last12/Class1.lean"),
    2895: ("Last12.Class5.infinite", "lean/Last12/Class5.lean"),
    27490: ("Last12.Class5.infinite", "lean/Last12/Class5.lean"),
    34884: ("Last12.Class5.infinite", "lean/Last12/Class5.lean"),
    34888: ("Last12.Class5.infinite", "lean/Last12/Class5.lean"),
    3758: ("Class21.Census.infinite", "lean/Class21/Presentation.lean"),
    27477: ("Class12.Census.infinite", "lean/Class12/Presentation.lean"),
}
SEP = " | "


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_original(name):
    data = (ROOT / ("data" if name == "pres12.txt" else "doc") / name).read_bytes()
    require(hashlib.sha256(data).hexdigest() == DIGESTS[name], f"{name} differs from the archived input")
    return data.decode("ascii").splitlines()


def generate():
    presentations = read_original("pres12.txt")
    base = read_original("class12-original.txt")
    literals = (ROOT / "lean/Crown/Census.lean").read_text(encoding="utf-8").splitlines()
    require(len(presentations) == len(set(presentations)) == len(base) == 53700,
            "wrong number of presentations or duplicate presentation")
    classes = (ROOT / "hard" / "left.txt").read_text().splitlines()
    ledger = []
    table = ["line\tclass\tpresentation\ttwo_generator_form\tverdict\tnotes\tlean_theorem"]
    before, after = Counter(), Counter()
    for i, (presentation, row) in enumerate(zip(presentations, base), 1):
        word, verdict, order, gid, structure, method = row.split(SEP)
        require(word == presentation and sum(map(len, word.split())) == 12, f"wrong word on line {i}")
        require((verdict == "UNKNOWN") == (i in FIVE), f"unexpected historical status on line {i}")
        if verdict == "FINITE":
            require(order.isdigit() and int(order) > 0, f"invalid finite order on line {i}")
        else:
            require([order, gid, structure] == ["-"] * 3, f"nonfinite entry with order data on line {i}")
        before[verdict] += 1
        if i in FIVE:
            number, expected = FIVE[i]
            require(word == expected and method == f"OPEN [class {number}]", f"wrong class on line {i}")
            notes = f"hard/proof/class{number}.md"
            require((ROOT / notes).is_file(), f"missing {notes}")
            theorem = "-"
            if i in RESOLVED:
                theorem, src = RESOLVED[i]
                require((ROOT / src).is_file(), f"missing {src}")
                if number in (1, 5):
                    notes = f"hard/proof/infinite{number}.md"
                    require((ROOT / notes).is_file(), f"missing {notes}")
                    require(theorem == f"Last12.Class{number}.infinite", f"wrong theorem on line {i}")
                    words = ["[" + ",".join("." + c for c in w) + "]" for w in word.split()]
                    third = "true" if "c" in word.lower() else "false"
                    declaration = f"def row{i} : Pres {third} := [{','.join(words)}]"
                    require(declaration in literals, f"Lean relators differ on line {i}")
                    method = f"CURV [class {number}]"
                else:
                    require(theorem == f"Class{number}.Census.infinite", f"wrong theorem on line {i}")
                    method = f"LEAN [class {number}]"
                verdict = "INFINITE"
                row = SEP.join((word, verdict, order, gid, structure, method))
            table.append("\t".join([str(i), str(number), word, classes[number - 1], verdict, notes, theorem]))
        after[verdict] += 1
        ledger.append(row)
    require(before == {"FINITE": 33031, "INFINITE": 20661, "UNKNOWN": 8}, "unexpected base totals")
    require(after == {"FINITE": 33031, "INFINITE": 20668, "UNKNOWN": 1}, "unexpected current totals")
    require({i for i, (old, new) in enumerate(zip(base, ledger), 1) if old != new} == set(RESOLVED),
            "changed unexpected rows")
    direct = {"AB", "TC", "DS", "LIS"}
    extra = [row for row in ledger if row.split(SEP)[-1].split()[0] not in direct]
    require(len(extra) == 65, "wrong number of hard cases")
    hard = ["# The 65 length-12 presentations left open by the three standard passes.",
            "# Format as in results/class12.txt. See hard/README.md."] + extra
    return {
        "results/class12.txt": ledger, "results/five.tsv": table,
        "hard/hard.txt": hard, "results/summary.md": render(ledger).splitlines()
    }, after


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="regenerate the ledger, five-case index, hard cases and summary")
    args = cli.parse_args()
    outputs, counts = generate()
    for filename, lines in outputs.items():
        path = ROOT / filename
        content = ("\n".join(lines) + "\n").encode("utf-8")
        if args.write:
            path.write_bytes(content)
        require(path.read_bytes() == content, f"{filename} is stale. Run src/ledger.py --write")
    pending = {number for i, (number, _) in FIVE.items() if i not in RESOLVED}
    suffix = ""
    if pending:
        ids = ", ".join(map(str, sorted(pending)))
        suffix = (" in class " if len(pending) == 1 else " in classes ") + ids
    print(f"53,700 rows, {counts['FINITE']:,} finite, {counts['INFINITE']:,} infinite, "
          f"{counts['UNKNOWN']} open{suffix}")
    for line, (name, _) in RESOLVED.items():
        print(f"  {line:5}  {FIVE[line][1]:16}  {name}")


if __name__ == "__main__":
    main()
