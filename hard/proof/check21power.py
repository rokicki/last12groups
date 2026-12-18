#!/usr/bin/env python3
"""Independent check for diagrams with an exterior for powers of b a^(h-1)."""
from itertools import product
from pathlib import Path
import check21 as c

here = Path(__file__).resolve().parent
rim = 13


def extend_graph(h):
    # The new slot is positive. It has no forbidden fold with an interior
    # position. The index increases by h at successive copies of this slot.
    for i in range(5):
        s, a = c.letter(i)
        t, b = c.letter((i+1) % 5)
        if s == t:
            step = (b-a if s > 0 else a-b) % 4
            c.require(step != h, "shared exterior run", i)
    if rim not in c.arc:
        c.base.append((1, 0))
        c.arc[rim] = (5,)
        c.nxt[rim] = c.prev[rim] = rim
        c.left = {i: [l for l in c.arc if c.matches(c.arc[i], c.arc[c.nxt[l]])]
                  for i in c.arc}
        c.right = {l: [i for i in c.arc if l in c.left[i]] for l in c.arc}
    c.turn[rim] = (h-1) % 4


def verify(h):
    scale, v0, f0 = c.read_table(here / "search" / "nonnegative21.txt")
    extend_graph(h)
    with (here / f"edge21_{h}.txt").open(encoding="ascii") as f:
        unit, price = map(int, next(f).split())
        c.require(unit > 0 and price <= unit and unit % scale == 0)
        v = {k: z*(unit//scale) for k, z in v0.items()}
        g = {k: z*(unit//scale) for k, z in f0.items()}
        p = {}
        for line in f:
            kind, *digits = line.split()
            *indices, value = map(int, digits)
            table = {"V": v, "F": g, "P": p}[kind]
            key = tuple(indices)
            c.require(key not in table and all(i in c.arc for i in key))
            if kind != "P":
                c.require(len(key) == 4 and rim in key)
            if kind == "V":
                c.require(value >= 0)
            table[key] = value
    print("Class 21 exterior  h", h, "unit", unit, "price", price)
    for a, b, d in product(c.left[rim], repeat=3):
        c.require(g[a,b,rim,c.nxt[d]] <= price + p[b,d] - p[a,b],
                  "exterior", a, b, d)
    print("PASS  exterior triples", len(c.left[rim])**3)
    c.check_edges(v, g)
    c.check_faces(unit, g)
    c.check_vertices(unit, v)


if __name__ == "__main__":
    verify(0)
    verify(3)
