#!/usr/bin/env python3
"""Exact curvature certificate for aaa, abb, acbccc. See class12.md.

Only the standard library is needed. The numbers in TABLE are contributions
at the initial and terminal ends of an arc, in the positive c direction.
"""
from itertools import product

# The face with start t has boundary e_{t+d} for d in OFFSETS.
OFFSETS = (0, 1, 2, -5)
# Each entry lists the edge positions in one arc, in positive c order.
ARCS = ((0,), (1,), (2,), (3,), (0,), (1, 2), (3,), (0, 1), (2,), (3,))
FACES = ((0, 1, 2, 3), (4, 5, 6), (7, 8, 9))
BUDGET = (3, 3, 1, 5, 1, 4, 1, 0, 1, 5)
TABLE = [line.split() for line in """
-- 15 11 33 -- -- 13 -- 11 35
15 -- 11 33 11 -- 13 -- 11 35
11 11 -- 33 11 -- 11 -- -- 33
33 33 33 -- 51 -- -- -- 33 --
-- 11 11 51 -- -- 11 -- 11 51
-- -- -- -- -- -- -- 13 -- --
13 13 11 -- 11 -- -- -- 11 --
-- -- -- -- -- 13 -- -- -- --
11 11 -- 33 11 -- 11 -- -- 33
35 35 33 -- 51 -- -- -- 33 --
""".strip().splitlines()]
I = range(len(ARCS))


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def compatible(u, v):
    """Same sequence of directed edges for two different face starts."""
    if len(u) != len(v):
        return False
    shifts = {(OFFSETS[i] - OFFSETS[j]) % 24 for i, j in zip(u, v)}
    return len(shifts) == 1 and 0 not in shifts


def verify():
    # Check that we have every possible side after removing degree-two vertices.
    for length in (1, 2, 3):
        runs = [tuple((i + k) % 4 for k in range(length)) for i in range(4)]
        possible = {a for a in runs if any(compatible(a, b) for b in runs)}
        require(possible == {a for a in ARCS if len(a) == length}, length, possible)
    cuts = {tuple(ARCS[i] for i in face) for face in FACES}
    require(cuts == {((0,), (1,), (2,), (3,)), ((0,), (1, 2), (3,)),
                     ((0, 1), (2,), (3,))})
    nxt = {}
    for face in FACES:
        require(sum(BUDGET[i] for i in face) == 6 * (len(face) - 2), face)
        for i, j in zip(face, face[1:] + face[:1]):
            nxt[i] = j
    for i, j in product(I, repeat=2):
        cell = TABLE[i][j]
        require(cell == TABLE[j][i], i, j, "asymmetry")
        require((cell != "--") == compatible(ARCS[i], ARCS[j]), i, j)
        if cell != "--":
            s, t = map(int, cell)
            require(min(s, t) >= 1 and s+t <= BUDGET[i]+BUDGET[j], i, j, cell)

    # At a positive corner i the edge indices change by 1 + 4 * turn[i].
    # At a negative corner j the corresponding change has opposite sign.
    turn = {}
    for i in I:
        delta = OFFSETS[ARCS[nxt[i]][0]] - OFFSETS[ARCS[i][-1]] - 1
        require(delta % 4 == 0, i)
        turn[i] = (delta // 4) % 6

    # Start at the corner just after arc i (in the positive face order).
    # Move around the vertex across terminal ends i,j, then across the
    # initial ends nxt[j],nxt[k]. The residue changes by turn[i]-turn[j].
    moves = [[] for i in I]
    for i, j, k in product(I, repeat=3):
        end, start = TABLE[i][j], TABLE[nxt[j]][nxt[k]]
        if "--" not in (end, start):
            moves[i].append((k, turn[i] - turn[j], int(end[1]) + int(start[0])))

    # Min-plus dynamic programming, keeping the starting corner, current
    # corner and accumulated residue. All candidate closed walks are allowed.
    dist = {(i, i, 0): 0 for i in I}
    for degree in range(2, 12, 2):
        out = {}
        for (initial, i, residue), value in dist.items():
            for k, jump, cost in moves[i]:
                state = (initial, k, (residue + jump) % 6)
                out[state] = min(out.get(state, value + cost), value + cost)
        dist = out
        if degree >= 4:
            minima = [dist.get((i, i, 0)) for i in I]
            best = min(m for m in minima if m is not None)
            print(f"degree {degree:2d}   minimum {best:2d}   by start {minima}")
            require(best >= 12, degree, minima)
    print("PASS   Every degree >= 12 costs at least 12 by positivity.")


if __name__ == "__main__":
    verify()
