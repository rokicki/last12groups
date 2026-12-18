#!/usr/bin/env python3
"""Verify the integer inequalities used for the four free generators."""
from itertools import product
from pathlib import Path
import check21 as c

here = Path(__file__).resolve().parent
t, m = 13, ~13


def verify():
    scale, v0, f0 = c.read_table(here / "search" / "nonnegative21.txt")
    # Both orientations of a one-edge exterior arc. There is no pairing
    # of two exterior arcs. Slot 5 occurs on the exterior only.
    c.base.append((1, 0))
    c.arc[t], c.arc[m] = (5,), (~5,)
    for i, delta in [(t, -1), (m, 1)]:
        c.nxt[i] = c.prev[i] = i
        c.turn[i] = delta % 4
    c.left = {i: [l for l in c.arc if c.matches(c.arc[i], c.arc[c.nxt[l]])]
              for i in c.arc}
    c.right = {l: [i for i in c.arc if l in c.left[i]] for l in c.arc}
    # Equal consecutive signed letters cannot form an ordinary two-edge run.
    for i in range(5):
        c.require(c.letter(i) != c.letter((i+1) % 5))
    for i in [t, m]:
        c.require(all(j not in c.left[i] for j in (t,m)))
        c.require(len(c.left[i]) == 11)
    with (here / "free21.txt").open(encoding="ascii") as f:
        unit, price = map(int, next(f).split())
        c.require(unit == 660 and price == 649 and unit % scale == 0)
        v = {k: z*(unit//scale) for k, z in v0.items()}
        g = {k: z*(unit//scale) for k, z in f0.items()}
        p = {}
        for line in f:
            kind, *digits = line.split()
            *indices, value = map(int, digits)
            key = tuple(indices)
            c.require(all(i in c.arc for i in key))
            if kind == "P":
                c.require(len(key) == 2 and key not in p)
                p[key] = value
                continue
            a, l, i, b = key
            c.require(t in key or m in key)
            if kind == "V":
                c.require(value >= 0)
                table, mirror = v, (~b, ~i, ~l, ~a)
            else:
                c.require(kind == "F")
                table, mirror = g, (~b, ~c.nxt[l], ~c.prev[i], ~a)
            c.require(key not in table and mirror not in table)
            table[key] = table[mirror] = value

    def potential(i, a, b):
        return p[a,b] if i == t else -p[~c.nxt[b], ~c.nxt[a]]

    print("Class 21 free subgroup  unit", unit, "price", price)
    for i in (t, m):
        potentials = [potential(i,a,b) for a,b in product(c.left[i], repeat=2)]
        spread = max(potentials) - min(potentials)
        c.require(spread <= 501)
        for a, b, d in product(c.left[i], repeat=3):
            c.require(g[a,b,i,c.nxt[d]] <= price + potential(i,b,d) - potential(i,a,b),
                      "exterior", i, a, b, d)
        print("PASS  exterior", i, "triples", len(c.left[i])**3, "spread", spread)
    c.check_edges(v, g)
    c.check_faces(unit, g)
    c.check_vertices(unit, v)


if __name__ == "__main__":
    verify()
