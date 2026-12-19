"""The directed graph at degree at least twelve and the exceptional vertices."""

from collections import defaultdict
from itertools import combinations_with_replacement, product

from charges import double, rectangle, single, triple
from moves import entry
from stars import HIGH, cache, compatible, observed, reflect


@cache
def outside(i):
    """All lists on the exterior side of an unmarked gap, missing color i."""
    return ([(a,) for a in range(4)] +
            [(a, b) for a, b in combinations_with_replacement(range(4), 2)
             if a == b or a ^ b == i])


@cache
def boundary(parity, a, b):
    """Possible opposite ends of the edge between lists a and b."""
    if not set(a).isdisjoint(b):
        return []
    key = False, False, len(a) == 2, len(b) == 2, a, b
    sixes = observed(2+parity).get(key, ())
    return [(g, 1) for g in sixes] + [((), k) for k in HIGH]


def blocks(p):
    for a in range(4):
        yield (a,), ((a,),), ()
    for a, b in product(range(4), repeat=2):
        if a ^ b not in (1, 2+p):
            continue
        x = tuple(sorted((a, b ^ 1)))
        y = tuple(sorted((b, a ^ 1)))
        key = True, False, False, False, x, y
        fours = observed(3-p)[key]
        assert len(fours) == 1
        yield (a, b), (x, y), fours[0]


def reverse_state(v):
    p, a, b, (g, t) = v
    return p, b, a, (reflect(g), t)


def graph(price):
    """Enumerate one- and two-face blocks. Join them to form rim sectors."""
    arcs = set()
    incoming, outgoing = defaultdict(set), defaultdict(set)
    high = ((), -3)
    for p in range(2):
        for word, faces, four in blocks(p):
            length = len(word)
            q = (p+length) % 2
            step = sum((-1)**(p+i) * entry(1, a) for i, a in enumerate(word))
            for a, b in product(outside(3-p), outside(3-q)):
                for r, s in product(boundary(p, a, faces[0]), boundary(q, faces[-1], b)):
                    if four:
                        x, y = faces
                        if not compatible(p, False, a, x, y, r[0], four):
                            continue
                        if not compatible(1-p, False, x, y, b, four, s[0]):
                            continue
                        key = double(p, a, b, r, s, four, high)
                    else:
                        if not compatible(p, False, a, faces[0], b, r[0], s[0]):
                            continue
                        key = single(p, a, word[0], b, r, s, -3)
                    left = (p, a, faces[0], r)
                    right = (q, faces[-1], b, s)
                    arcs.add((left, right, length, price[key], step))
                    if word in ((0,), (0, 1)):
                        incoming[right].add((left, word))
                    if word in ((0,), (1, 0)):
                        outgoing[left].add((right, word))
    for middle in incoming.keys() & outgoing.keys():
        if not rectangle(middle[3][0], 2+middle[0]):
            continue
        for (u, x), (v, y) in product(incoming[middle], outgoing[middle]):
            if x + y != (0, 1, 0):
                continue
            key = triple(u[0], u[1], v[2], int(len(x) == 2), u[3], v[3], high, high)
            arcs.add((u, v, 3, price[key], -3 * (-1)**u[0]))
    return arcs


def normalized(arcs, price, scale):
    """Each edge has nonnegative loss relative to a rate of 4/5."""
    states = sorted({v for row in arcs for v in row[:2]})
    index = {v: i for i, v in enumerate(states)}
    rev = [index[reverse_state(v)] for v in states]
    potential = []
    for i, v in enumerate(states):
        assert rev[rev[i]] == i
        if rev[i] == i:
            potential.append(0)
        elif rev[i] < i:
            potential.append(-potential[rev[i]])
        else:
            potential.append(price["N", v])
    adj = [[] for _ in states]
    for u, v, n, cost, step in arcs:
        i, j = index[u], index[v]
        assert (states[rev[j]], states[rev[i]], n, cost, -step) in arcs
        loss = 4 * (scale // 5) * n + potential[j] - potential[i] - cost
        assert loss >= 0 and step != 0 and 1 <= n <= 3
        adj[i].append((loss, j, n, step))
    print("large vertices", len(states), "states", len(arcs), "arcs")
    return [sorted(edges) for edges in adj], rev


def paths(adj, root, scale):
    """Least losses of paths staying at nonnegative height, up to length 15."""
    bound = [scale // 5 * (30 - max(12, 2*r - 2)) for r in range(16)]
    levels = [{} for _ in bound]
    levels[0][root, 0] = 0
    for r in range(15):
        for (i, h), d in levels[r].items():
            for loss, j, n, step in adj[i]:
                value = d + loss
                if value >= bound[r]:
                    break
                k = r + n
                if k > 15 or h+step < 0 or value >= bound[k]:
                    continue
                state = (j, h+step)
                if value < levels[k].get(state, bound[k]):
                    levels[k][state] = value
    return levels


def check_large(price, scale):
    adj, rev = normalized(graph(price), price, scale)
    low = {j for row in adj for _, j, _, step in row if step < 0}
    low &= {i for i, row in enumerate(adj) if any(step > 0 for _, _, _, step in row)}
    assert {rev[i] for i in low} == low
    roots = sorted(i for i in low if i <= rev[i])
    print(len(low), "possible minima,", len(roots), "up to reversal")
    joined = [0] * 15
    for i in roots:
        forward = paths(adj, i, scale)
        backward = paths(adj, rev[i], scale)
        for half in range(6, 15):
            target = (30-2*half) * (scale // 5)
            for delta in (-1, 0, 1):
                a, b = forward[half+delta], backward[half-delta]
                for (v, h), first in a.items():
                    last = b.get((rev[v], h))
                    if last is not None:
                        joined[half] += 1
                        assert first + last >= target, (2*half, i, v, h)
    print("joins at lengths 12,14,...,28", joined[6:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from charges import prices
    check_large(*prices())
