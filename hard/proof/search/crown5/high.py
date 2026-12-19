"""Generate high-center walks directly from the allowable spokes."""

from collections import defaultdict
from itertools import product

from local5 import edge, facing, options, reflect, tagged
from space import boundary
from stars import degree, rotate, splits, stars


def options_for_tag(u):
    return (0,) if u else (0, 1)


def layers(s, g):
    """The states on successive layers are consecutive neighbors and tags."""
    p, m = g
    n = len(p)
    ops, adj = options(g, s.pairs, s.triples)
    small = set()
    if n == 10:
        for i, j in splits(g):
            if m[i] + m[j] == 1:
                small.add(j if m[i] else i)
    out = []
    for t in range(n):
        j = (t + 1) % n
        prev, here, nxt = ops[t - 1], ops[t], ops[j]
        arcs = []
        for a, l in enumerate(prev):
            for b in adj[t - 1][a]:
                u = here[b]
                if t in small and not u:
                    continue
                for c in adj[t][b]:
                    r = nxt[c]
                    ext = (p[t - 2], p[j]) if m[t] else ()
                    e, rev = edge(t % 2, (), u, l, r, p[t - 1], p[t], *ext)
                    v = s.id.get(e)
                    if not v:
                        # No instance at the opposite low endpoint.
                        assert u
                        continue
                    ban = s.ban[v]
                    if ban < 0:
                        continue
                    for x, y, z in product(*map(options_for_tag, (l, u, r))):
                        k = tagged((n == 10) + 2 * y + 4 * x + 8 * z, t % 2, rev)
                        if ban and not (ban & k):
                            continue
                        i0 = 4 * (a * len(here) + b) + 2 * x + y
                        i1 = 4 * (b * len(nxt) + c) + 2 * y + z
                        arcs.append((i0, i1, (-1) ** t * (16 * v + k)))
        out.append(arcs)
    return out


def on_cycles(layers, keys):
    """Keep only transitions belonging to some closed walk of one turn."""
    valid = [[q for q in layer if abs(q[2]) in keys] for layer in layers]
    n = len(valid)
    t = min(range(n), key=lambda k: len(valid[k]))
    if not valid[t]:
        return [[] for i in valid]
    stack = rotate(valid, t)
    start = {a: 1 << a for a, b, w in stack[0]}
    forward = [start]
    for layer in stack[:-1]:
        x = forward[-1]
        y = defaultdict(int)
        for a, b, w in layer:
            y[b] |= x.get(a, 0)
        forward.append(y)
    backward = start
    for k in reversed(range(n)):
        f = forward[k]
        u = defaultdict(int)
        keep = []
        for a, b, w in stack[k]:
            y = backward.get(b, 0)
            if y & f.get(a, 0):
                keep.append((a, b, w))
                u[a] |= y
        stack[k] = keep
        backward = u
    return rotate(stack, -t)


def long_graph(s):
    """All possible high spokes at degree >= 12, including both orientations."""
    states = {}
    arcs = []

    def index(x):
        return states.setdefault(x, len(states))

    for v, key in enumerate(s.keys[1:], 1):
        ban = s.ban[v]
        if ban < 0:
            continue
        for t in (0, 1):
            if key[t]:
                continue
            for h, view in enumerate((key, reflect(key))):
                l, u, r, p, q, e, f = facing(view, t)
                a = t, l, u, p, e, q if degree(l) == 4 else ()
                b = 1 - t, u, r, q, p if degree(r) == 4 else (), f
                for x, y, z in product(*map(options_for_tag, (l, u, r))):
                    k = tagged(1 + 2 * y + 4 * x + 8 * z, t, t ^ h)
                    if not ban or (ban & k):
                        arcs.append(
                            (index(a + (x, y)), index(b + (y, z)), (-1) ** t * (16 * v + k))
                        )
    return list(states), arcs


def cyclic(arcs, keys):
    arcs = [(a, b, w) for a, b, w in arcs if abs(w) in keys]
    while True:
        starts = {a for a, b, w in arcs}
        stops = {b for a, b, w in arcs}
        if starts == stops:
            return arcs
        arcs = [q for q in arcs if q[0] in stops and q[1] in starts]


def generate(s, exclude):
    low_rows = list(s.low_table(exclude))
    high_rows = []
    for n in (8, 10):
        for g in stars(n):
            if splits(g) is not None:
                high_rows.append((g, layers(s, g)))
        print("High stars through", n, len(high_rows), flush=True)
    states, large = long_graph(s)
    keys = set(range(1, s.codes))
    # Each external spoke occurs with opposite signs at the two ends.
    while True:
        seen = set()
        active = []
        for q, rows in low_rows:
            out = boundary(q, rows)
            if all(abs(w) in keys for w in out):
                active.append((q, rows))
                seen.update(out)
        low_rows = active
        cnt = 0
        for i, (g, L) in enumerate(high_rows):
            arcs = on_cycles(L, keys)
            high_rows[i] = g, arcs
            for a in arcs:
                seen.update(w for x, y, w in a)
                cnt += len(a)
        large = cyclic(large, keys)
        seen.update(w for x, y, w in large)
        new = {w for w in seen if w > 0 and -w in seen}
        print("Active", len(low_rows), cnt, len(large), len(new), flush=True)
        if new == keys:
            break
        assert new < keys
        keys = new
    return low_rows, high_rows, states, large
