#!/usr/bin/env python3
"""Integer curvature certificate for class 21. See class21.md.

The inputs are the literal census word, the order-four factor and a table
of integers. The search code, LP packages and GAP are not used.
"""
from heapq import heappop, heappush
from itertools import product
from pathlib import Path


def require(test, *detail):
    if not test:
        raise ValueError(detail)


# Lift the second relator under the map sending a and b to 1 mod 4.
# Use the first surviving edge as offset 0. An inverse edge B traverses
# the b-edge indexed by the level AFTER the step.
def lift(word):
    edges = []
    level = 0
    for letter in word:
        step = 1 if letter.islower() else -1
        if letter.lower() == "b":
            edges.append((step, (level + min(0, step)) % 4))
        level = (level + step) % 4
    require(level == 0)
    return [(sign, (i - edges[0][1]) % 4) for sign, i in edges]


base = lift("ababABBB")
require(base == [(1, 0), (1, 2), (-1, 1), (-1, 0), (-1, 3)])


def reverse(arc):
    return tuple(~i for i in reversed(arc))


def letter(i):
    if i >= 0:
        return base[i]
    sign, index = base[~i]
    return -sign, index


# Both arguments are read along the respective oriented face boundaries.
# Reverse the second arc to compare it with the first. All differences
# of indices must agree since a face has a single offset. A reversed copy
# of the very same position across any edge would give a cancellable pair.
def matches(x, y):
    if len(x) != len(y):
        return False
    differences = set()
    for i, j in zip(x, reverse(y)):
        s, a = letter(i)
        t, b = letter(j)
        if s != t or i == j:
            return False
        differences.add((a - b) % 4)
    return len(differences) == 1


def runs(n):
    pos = [tuple((i + j) % 5 for j in range(n)) for i in range(5)]
    all_runs = pos + [reverse(arc) for arc in pos]
    return {x for x in pos if any(matches(x, y) for y in all_runs)}


require(runs(1) == {(i,) for i in range(5)})
require(runs(2) == {(2, 3), (3, 4)})
require(not runs(3))

# A tag labels the corner at the END of an arc in the oriented face.
# Its mirror ~i labels the same corner after reversing the orientation.
shapes = [
    [(0,), (1,), (2,), (3,), (4,)],
    [(0,), (1,), (2,), (3, 4)],
    [(0,), (1,), (2, 3), (4,)],
]
faces = []
arc = {}
nxt = {}
first = 0
for shape in shapes:
    tags = tuple(range(first, first + len(shape)))
    first += len(tags)
    faces.extend([tags, reverse(tags)])
    for i, j, incoming in zip(tags, tags[1:] + tags[:1], shape):
        nxt[i], nxt[~j] = j, ~i
        arc[i] = incoming
for i in range(first):
    arc[~i] = reverse(arc[nxt[i]])
prev = {j: i for i, j in nxt.items()}


def gap(i):
    """Change in the level at this corner, from incoming head to outgoing tail."""
    s, a = letter(arc[i][-1])
    t, b = letter(arc[nxt[i]][0])
    return (b + (t < 0) - a - (s > 0)) % 4


turn = {i: gap(i) for i in arc}
require(all((turn[i] + turn[~i]) % 4 == 0 for i in arc))
# l immediately precedes i on the circuit of a vertex when i's incoming
# arc is identified with the outgoing arc of l.
left = {i: [l for l in arc if matches(arc[i], arc[nxt[l]])] for i in arc}
right = {l: [i for i in arc if l in left[i]] for l in arc}


def read_table(filename=None):
    vertex, face = {}, {}
    path = Path(__file__).with_name("weights21.txt") if filename is None else Path(filename)
    with path.open(encoding="ascii") as f:
        unit = int(next(f))
        require(unit > 0)
        for line in f:
            kind, *fields = line.split()
            a, l, i, b, value = map(int, fields)
            require(kind in ("V", "F") and all(j in arc for j in (a, l, i, b)))
            if kind == "V":
                table, mirror = vertex, (~b, ~i, ~l, ~a)
                require(value >= 0, "negative endpoint")
            else:
                table, mirror = face, (~b, ~nxt[l], ~prev[i], ~a)
            key = a, l, i, b
            require(key not in table and mirror not in table, "duplicate", key)
            table[key] = table[mirror] = value
    return unit, vertex, face


def check_edges(vertex, face):
    count = 0
    for i in arc:
        j = prev[i]
        for l in left[i]:
            r = nxt[l]
            require(j in left[r])
            for a, b, c, d in product(left[l], right[i], left[j], right[r]):
                endpoints = vertex[a, l, i, b] + vertex[c, j, r, d]
                sides = face[c, l, i, b] + face[a, j, r, d]
                require(endpoints <= sides, "edge", a, l, i, b, c, j, r, d)
                count += 1
    print("PASS  edge configurations", count)


def check_faces(unit, face):
    for cycle in faces:
        n = len(cycle)
        bound = (n - 2) * unit
        count = 0
        for around in product(*(left[i] for i in cycle)):
            # around[k] is the corner just before cycle[k] at that vertex.
            total = sum(face[around[k-1], around[k], i, nxt[around[(k+1) % n]]]
                        for k, i in enumerate(cycle))
            require(total <= bound, "face", cycle, around)
            count += 1
        print("PASS  face", cycle, "configurations", count)


def check_vertices(unit, vertex):
    # A length-three window advances one corner at a time. Every arc of
    # this directed graph reads one quadruple, paying its V weight.
    windows = [(a, l, i) for l in arc for a in left[l] for i in right[l]]
    number = {w: j for j, w in enumerate(windows)}
    edges = [[(number[l, i, b], turn[i], vertex[a, l, i, b]) for b in right[i]]
             for a, l, i in windows]
    size = len(windows)
    bound = 2 * unit
    best = bound + 1
    for start in range(size):
        # Any cyclic walk can start at its least numbered window.
        # Separate depths 0, 1 and >=2, so that the closing edge is
        # checked only after at least two previous edges. Only paths of
        # cost at most the bound need to be continued by nonnegativity.
        dist = [bound + 1] * (3 * size * 4)
        dist[start * 4] = 0
        queue = [(0, start, 0, 0)]
        while queue:
            cost, i, residue, depth = heappop(queue)
            if dist[(depth * size + i) * 4 + residue] != cost:
                continue
            step = min(depth + 1, 2)
            for j, delta, charge in edges[i]:
                total = cost + charge
                if j < start or total > bound:
                    continue
                rem = (residue + delta) % 4
                if depth == 2 and j == start and rem == 0:
                    require(total >= bound, "vertex", start, total)
                    best = min(best, total)
                slot = (step * size + j) * 4 + rem
                if total < dist[slot]:
                    dist[slot] = total
                    heappush(queue, (total, j, rem, step))
    print("PASS  vertex windows", size, "minimum cost",
          best if best <= bound else f"> {bound}")


def check_witness():
    # Products act from left to right on 1,...,8.
    points = tuple(range(1, 9))
    a = (1, 4, 6, 2, 7, 3, 5, 8)
    b = (2, 5, 1, 3, 6, 8, 4, 7)
    images = {"a": a, "b": b}
    for k, perm in [("A", a), ("B", b)]:
        images[k] = tuple(perm.index(i) + 1 for i in points)

    def evaluate(word):
        result = points
        for k in word:
            result = tuple(images[k][i-1] for i in result)
        return result

    require(evaluate("aaaa") == evaluate("ababABBB") == points)
    require(evaluate("bbbb") == points[::-1])
    print("PASS  permutation image detects b^4")


if __name__ == "__main__":
    check_witness()
    u, v, f = read_table()
    print("Class 21  unit", u)
    check_edges(v, f)
    check_faces(u, f)
    check_vertices(u, v)
