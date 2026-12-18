#!/usr/bin/env python3
"""Exact check of the C2 * Z certificate for b^3 and cb^2. Standard library."""
from collections import defaultdict
from heapq import heappush, heappop
from itertools import product
from pathlib import Path


def require(condition, *details):
    if not condition:
        raise ValueError(details)


def read(path):
    costs = {}
    with path.open() as src:
        unit, correction = map(int, next(src).split())
        for line in src:
            kind, *rest = line.split()
            *key, value = map(int, rest)
            key = (kind, *key)
            require(key not in costs and kind in ('y', 'z'), key)
            require(kind == 'y' or value >= 0, key, value)
            costs[key] = value
    require(unit > 0 and unit % 2 == 0 and abs(correction) < unit // 2)
    return unit, correction, costs


def check(path):
    unit, correction, costs = read(path)
    seen = set()

    def cost(*key):
        seen.add(key)
        return costs[key]

    # Each row records the original edge positions of its consecutive sides.
    offset = (0, 1, 2, -5)
    cuts = (((0,), (1,), (2,), (3,)), ((0,), (1, 2), (3,)),
            ((0, 1), (2,), (3,)))
    arc = sum(cuts, ())
    rim = 10
    index = 0
    faces = []
    for row in cuts:
        require(sum(row, ()) == tuple(range(4)))
        faces.append(tuple(range(index, index + len(row))))
        index += len(row)
    shape = {i: t for t, f in enumerate(faces) for i in f}
    shape[rim] = 3
    successor = {i: j for f in faces for i, j in zip(f, f[1:] + f[:1])}
    predecessor = {j: i for i, j in successor.items()}

    def paired(u, v):
        if len(u) != len(v):
            return False
        diff = {(offset[a] - offset[b]) % 24 for a, b in zip(u, v)}
        return len(diff) == 1 and 0 not in diff

    for length in (1, 2, 3):
        runs = [tuple((s + j) % 4 for j in range(length)) for s in range(4)]
        allowed = {u for u in runs if any(paired(u, v) for v in runs)}
        require(allowed == {u for u in arc if len(u) == length}, length)
    choices = [[j for j, v in enumerate(arc) if paired(u, v)] +
               ([rim] if len(u) == 1 else []) for u in arc]

    # Decorate the entire face first, then collect possible decorated sides.
    # Side record (i, j, a, b) gives this side, opposite, previous and next mates.
    sides = defaultdict(set)
    face_count = 0
    for f in faces:
        for opposite in product(*(choices[i] for i in f)):
            charge = 0
            for t, i in enumerate(f):
                j, a, b = opposite[t], opposite[t-1], opposite[(t+1) % len(f)]
                sides[i, j].add((i, j, a, b))
                charge += cost('y', i, j, a, b)
            require(charge <= unit * (len(f) - 2), f, opposite, charge)
            face_count += 1

    def label(rec, end):
        i, j, a, b = rec
        visible, other = (a, b) if end == 0 else (b, a)
        flag = shape[other] if shape[i] in (1, 2) else -1
        return (i, visible, flag)

    def weight(end, u, v):
        (i, a, h), (j, b, k) = sorted((u, v))
        return cost('z', end, i, j, a, b, h, k)

    outer = (rim, rim, -1)
    edge_count = 0
    for (i, j), left in list(sides.items()):
        if i > j:
            continue
        right = sides[j, i] if j != rim else [(rim, i, rim, rim)]
        require(right, i, j)
        for a, b in product(left, right):
            price = cost('y', *a) + (cost('y', *b) if j != rim else unit // 2)
            total = sum(weight(t, label(a, t), label(b, t)) for t in (0, 1))
            require(total <= price, a, b, total, price)
            edge_count += 1
    require(seen == costs.keys(), 'unused entries', len(costs.keys() - seen))
    print('PASS  %d decorated faces, %d paired sides, %d entries'
          % (face_count, edge_count, len(costs)))

    # A state is one ordinary corner, from its arrival to its departure.
    # At a terminal arrival we follow the positive face order. At an initial
    # arrival we follow the reverse. Include corners meeting the rim twice.
    corners = set()
    for (i, j), group in sides.items():
        for rec in group:
            for end in (0, 1):
                _, k, flag = label(rec, end)
                h = successor[i] if end else predecessor[i]
                if end:
                    change = offset[arc[h][0]] - offset[arc[i][-1]]
                else:
                    change = offset[arc[h][-1]] - offset[arc[i][0]]
                corners.add((end, i, j, h, k, flag, change))
    nodes = sorted(corners)
    enter = defaultdict(list)
    for t, (end, i, j, h, k, flag, change) in enumerate(nodes):
        enter[end, i, j].append((t, (i, k, flag)))
    steps = [[] for _ in nodes]
    openings = [[], []]
    closing = {}
    for t, (end, i, j, h, k, flag, change) in enumerate(nodes):
        arrive, leave = (i, k, flag), (h, j, flag)
        if j == rim:
            openings[end].append((weight(end, outer, arrive), t, 0))
        if k == rim:
            closing[t] = (1-end, weight(1-end, leave, outer))
        else:
            for u, entry in enter[1-end, k, h]:
                steps[t].append((u, weight(1-end, leave, entry)))

    # Closed walks have even length at least four, so a terminal arrival is
    # always available. Stop at cost 2*unit, as all subsequent costs are >=0.
    tested = 0
    for start, (end, i, j, h, k, flag, change) in enumerate(nodes):
        if end == 0 or rim in (j, k):
            continue
        tested += 1
        heap = [(0, start, 0, 0)]
        done = set()
        while heap:
            value, t, residue, length = heappop(heap)
            if (t, residue, length) in done:
                continue
            done.add((t, residue, length))
            require((t, residue, length) != (start, 0, 4),
                    'underpriced interior vertex', start, value)
            new = (residue + nodes[t][-1]) % 24
            for u, w in steps[t]:
                if u not in closing and value + w < 2 * unit:
                    heappush(heap, (value + w, u, new, min(4, length + 1)))
    require(tested > 0)
    print('PASS  interior bound', 2*unit, 'from', tested, 'starting corners')

    # Open walks stop on first contact with the exterior, including an
    # immediate return at a boundary vertex of degree two.
    for first in (0, 1):
        heap, done, least = [], set(), {}
        for item in openings[first]:
            heappush(heap, item)
        while heap:
            value, t, residue = heappop(heap)
            if (t, residue) in done:
                continue
            done.add((t, residue))
            new = (residue + nodes[t][-1]) % 24
            if t in closing:
                last, w = closing[t]
                key = (last, new)
                least[key] = min(value + w, least.get(key, value + w))
            for u, w in steps[t]:
                heappush(heap, (value + w, u, new))
        for last in (0, 1):
            wanted = [12] if first == last else ([9, 21] if first else [15, 3])
            adjustment = correction * (1 - first - last)
            minimum = 3 * unit // 2 + adjustment
            require(all(x >= minimum for (s, d), x in least.items()
                        if s == last and d in wanted), first, last, least)
            print('PASS ', 'IT'[first] + 'IT'[last], 'required', minimum,
                  'minima', {d: least.get((last, d)) for d in wanted},
                  'all changes', min(x for (s, d), x in least.items() if s == last))


if __name__ == '__main__':
    check(Path(__file__).with_name('turnweights12.txt'))
