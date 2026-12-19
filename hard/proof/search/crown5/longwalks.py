"""Integer bounds and exhaustive testing of the remaining lengths."""

from collections import Counter

from stars import after, degree, improves, move, readings, rotate, splits, weight

# A balanced walk through degree 24, started at minimum height, never
# rises above 24. One step changes height by at most two.
STRIDE = 25


def reduce_costs(states, arcs, unit):
    """Potential for the bound 10/13 per step. Work in units scaled by 13."""
    m = len(states)
    outgoing = [[] for s in states]
    for a, b, c in arcs:
        outgoing[a].append((b, 13 * c - 10 * unit))
    v = [0] * m
    active = set(range(m))
    for _ in range(m):
        nxt = set()
        for a in active:
            for b, c in outgoing[a]:
                if v[a] + c > v[b]:
                    v[b] = v[a] + c
                    nxt.add(b)
        if not nxt:
            break
        active = nxt
    # Balance the two directions to improve pruning. The subsequent
    # check of every arc is the only use of the potential in the proof.
    rev = [0] * m
    for _ in range(m):
        changes = 0
        for a, b, c in arcs:
            u = rev[b] + 13 * c - 10 * unit
            if u > rev[a]:
                rev[a] = u
                changes += 1
        if not changes:
            break
    v = [(a - b) // 2 for a, b in zip(v, rev)]
    # At state b, the incoming edge ends in the list b[3].
    height = [(-1) ** (1 - b[0]) * min(weight(1, x) for x in b[3]) for b in states]
    pos = [[] for b in states]
    neg = [[] for b in states]
    for a, b, c in arcs:
        cost = 10 * unit - 13 * c + v[b] - v[a]
        assert cost >= 0
        assert states[a][0] != states[b][0]
        pos[a].append((b, height[b], cost))
        neg[b].append((a, -height[b], cost))
    print("Long bound holds on all", len(arcs), "transitions", flush=True)
    return pos, neg


def bounds(graph, cap):
    """Minimum cost to reach any state at height zero, dropping the endpoint."""
    m = len(graph)
    B = [[0] + [cap] * (STRIDE - 1)] * m
    layers = [B]
    for k in range(1, STRIDE):
        limit = 2 * min(k, 24 - k)
        prev = 2 * min(k - 1, 25 - k)
        A = []
        for edges in graph:
            scores = [cap] * (limit + 1)
            for b, y, c in edges:
                if c >= cap:
                    continue
                row = B[b]
                for h in range(max(0, -y), min(limit, prev - y) + 1):
                    val = row[h + y] + c
                    if val < scores[h]:
                        scores[h] = val
            A.append(scores)
        layers.append(A)
        B = A
    return layers


def half(pos, root, d, cap, bound):
    """Minimum half-path costs by length, state and height from root."""
    layers = [{root * STRIDE: 0}]
    for i in range(d // 2):
        remain = d - i - 1
        lower = bound[remain]
        dist = {}
        for code, c in layers[-1].items():
            a, h = divmod(code, STRIDE)
            for b, y, k in pos[a]:
                z = h + y
                if z < 0 or z >= len(lower[b]):
                    continue
                cost = c + k
                if cost + lower[b][z] >= cap:
                    continue
                x = b * STRIDE + z
                if cost < dist.get(x, cap):
                    dist[x] = cost
        if not dist:
            return ()
        layers.append(dist)
    return layers


def parts(L, neg, end, cap):
    """Recover every half-path under the given budget, not just the cheapest one."""

    def back(i, w, room):
        if not i:
            yield (w // STRIDE,), room
            return
        b, h = divmod(w, STRIDE)
        for a, y, k in neg[b]:
            z = h + y
            key = a * STRIDE + z
            if 0 <= z < STRIDE and L[i - 1].get(key, cap) + k < room:
                for path, v in back(i - 1, key, room - k):
                    yield path + (b,), v

    yield from back(len(L) - 1, end, cap)


def join(pos, neg, root, d, cap, forward, reverse):
    """Join at the same state and height, subtracting the two costs once each."""
    L = half(pos, root, d, cap, forward)
    if not L:
        return
    R = half(neg, root, d, cap, reverse)
    if not R:
        return
    for w in L[-1].keys() & R[-1].keys():
        if L[-1][w] + R[-1][w] >= cap:
            continue
        for p, room in parts(L, neg, w, cap - R[-1][w]):
            for q, _ in parts(R, pos, w, room + R[-1][w]):
                yield p + q[-2:0:-1]


def exclude(seq, pairs):
    d = len(seq)
    seq = rotate(seq, seq[0][0])
    assert all(s[0] == t % 2 for t, s in enumerate(seq))
    h = tuple(s[2] for s in seq)
    p = tuple(s[3] for s in rotate(seq, 1))
    m = tuple(int(degree(u) == 4) for u in h)
    g = p, m
    if not readings(g, 1, 2):
        return "inconsistent"
    ends = splits(g)
    if ends is None:
        return "split"
    for i, j in ends:
        if improves(d, j - i, degree(h[i]), degree(h[j])):
            return "split"
    for t, u in enumerate(h):
        if (1, after(t), move(g, t), u) in pairs:
            return "disk"
    raise AssertionError((g, h))


def check_long(states, arcs, unit, pairs):
    pos, neg = reduce_costs(states, arcs, unit)
    forward = bounds(pos, 42 * unit)
    reverse = bounds(neg, 42 * unit)
    # For a length d cycle, the sum of the potential differences is zero.
    for d in range(12, 25, 2):
        cap = (78 - 3 * d) * unit
        count = Counter()
        for root, row in enumerate(forward[d]):
            if max(row[0], reverse[d][root][0]) >= cap:
                continue
            for q in join(pos, neg, root, d, cap, forward, reverse):
                count[exclude(tuple(states[i] for i in q), pairs)] += 1
        print("Long degree", d, dict(count), flush=True)
