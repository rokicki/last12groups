#!/usr/bin/env python3
"""Boundary costs with one exterior corner and specified index change."""
import heapq

from check12 import ARCS, FACES, OFFSETS, TABLE, require, verify as interior
from check12free import EXTRA
from check12power import verify as closed


def costs(first):
    nxt = {i: j for f in FACES for i, j in zip(f, f[1:] + f[:1])}
    nxt[10] = 10
    delta = [OFFSETS[ARCS[nxt[i]][0]] - OFFSETS[arc[-1]]
             for i, arc in enumerate(ARCS)]
    row = EXTRA.split()
    table = [line + [entry] for line, entry in zip(TABLE, row)] + [row]
    heap = [(0, 10, 0, first)]
    done = set()
    finish = {}
    while heap:
        total, i, change, side = heapq.heappop(heap)
        if (i, change, side) in done:
            continue
        done.add((i, change, side))
        for j in range(11):
            item = table[i][j] if side else table[nxt[i]][nxt[j]]
            if item == "--":
                continue
            cost = total + int(item[side])
            if j == 10:
                key = (side, change)
                finish[key] = min(cost, finish.get(key, cost))
            else:
                new = (change + (2 * side - 1) * delta[j]) % 24
                heapq.heappush(heap, (cost, j, new, 1 - side))
    return finish


def verify():
    interior()
    closed(3, extra=EXTRA, price=5)
    for a in (0, 1):
        d = costs(a)
        for b in (0, 1):
            adjust = 1 - a - b
            minimum = min(v for (s, _), v in d.items() if s == b)
            require(minimum >= 8 + adjust, a, b, "wrap", minimum)
            joins = (12,) if a == b else ((9, 21) if a else (15, 3))
            values = [d[b, g] for g in joins]
            require(min(values) >= 10 + adjust, a, b, joins, values)
            within = []
            if a != b:
                g = 13 if a else 11
                within.append(d[b, g])
                require(d[b, g] >= 12, a, b, g, d[b, g])
            print("PASS ", "IT"[a] + "IT"[b], "wrap", minimum,
                  "junctions", values, "inside", within)


if __name__ == "__main__":
    verify()
