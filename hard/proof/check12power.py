#!/usr/bin/env python3
"""Integer check for the explicit infinite-order witnesses in class12proof.md."""
from itertools import product
from check12 import ARCS, BUDGET, FACES, OFFSETS, TABLE, compatible, require

# The last entry will be paired only with interior arcs of length one.
EXTERIOR = {
    2: "63 53 51 72 61 -- 52 -- 51 74 --",
    3: "36 16 15 47 34 -- 16 -- 25 45 --",
}


def verify(power, *, extra=None, price=6):
    row = (EXTERIOR[power] if extra is None else extra).split()
    table = [line + [entry] for line, entry in zip(TABLE, row)] + [row]
    budget = BUDGET + (price,)
    nxt = {i: j for face in FACES for i, j in zip(face, face[1:] + face[:1])}
    nxt[10] = 10
    shift = [(OFFSETS[ARCS[nxt[i]][0]] - OFFSETS[arc[-1]]) % 24
             for i, arc in enumerate(ARCS)] + [(1 + 4*power) % 24]
    require(shift[10] not in shift[:10], "a boundary run might have length two")
    for face in FACES:
        require(sum(budget[i] for i in face) == 6*(len(face)-2), face)
    for i, j in product(range(11), repeat=2):
        val = table[i][j]
        require(val == table[j][i], i, j)
        if max(i, j) == 10:
            allowed = i != j and len(ARCS[min(i, j)]) == 1
        else:
            allowed = compatible(ARCS[i], ARCS[j])
        require(allowed == (val != "--"), i, j, val)
        if allowed:
            weights = list(map(int, val))
            require(len(weights) == 2 and min(weights) >= 1
                    and sum(weights) <= budget[i] + budget[j], i, j, val)

    # This version walks one corner at a time with actual edge labels mod 24.
    # Include the exterior type on both signs, an enlargement of the possibilities.
    costs = {(i, i, 0): 0 for i in range(11)}
    minima = []
    for length in range(1, 11):
        out = {}
        for (orig, i, label), base in costs.items():
            for j in range(11):
                if length % 2:
                    entry, delta, digit = table[i][j], -shift[i], 1
                else:
                    entry, delta, digit = table[nxt[i]][nxt[j]], shift[i], 0
                if entry == "--":
                    continue
                key = (orig, j, (label + delta) % 24)
                value = base + int(entry[digit])
                out[key] = min(out.get(key, value), value)
        costs = out
        if length >= 4 and length % 2 == 0:
            best = min(cost for (i, j, label), cost in costs.items()
                       if i == j and label == 0)
            require(best >= 12, length, best)
            minima.append(best)
    print(f"PASS  c b^{power}   minima at degrees 4, 6, 8, 10 are {minima}")


if __name__ == "__main__":
    for exponent in EXTERIOR:
        verify(exponent)
