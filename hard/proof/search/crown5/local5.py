"""Admissible neighborhoods of a specified marked star."""

from functools import cache, lru_cache
from itertools import product

from stars import across, after, mirror, move, neighbors, outside, paint, stars


def triangle(g, t, u, v):
    # Orient the central face 1,2,3. Each center now sees the next one
    # at gap zero and the previous one at gap one.
    if t % 2 == 0:
        return move(g, t), move(u, -1), v
    return (mirror(move(g, (t + 1) % len(g[0]))), mirror(move(v, 1)), mirror(u))


def options(g, pairs, triples):
    p, _m = g
    d = len(p)
    ops = []
    for t in range(d):
        a = move(g, t)
        ops.append(tuple(v for v in neighbors(g, t) if (1, after(t), a, v) not in pairs))
    adj = []
    for t, left in enumerate(ops):
        a = (t + 1) % d

        def allowed(u, v, t=t, a=a):
            if not across(t % 2, d, p[t - 1], p[t], p[a], u, v):
                return False
            if u and v:
                if (after(t), after(a), move(u, -1), move(v, 1)) in pairs:
                    return False
                if d > 4 and triangle(g, t, u, v) in triples:
                    return False
            return True

        adj.append([tuple(j for j, v in enumerate(ops[a]) if allowed(u, v)) for u in left])
    return ops, adj


def rings(ops, adj):
    def grow(indices):
        n = len(indices)
        if n == len(ops):
            if indices[0] in adj[-1][indices[-1]]:
                yield tuple(o[j] for o, j in zip(ops, indices))
        else:
            for i in adj[n - 1][indices[-1]]:
                yield from grow(indices + (i,))

    for i in range(len(ops[0])):
        yield from grow((i,))


def low(pairs, triples):
    for d in (4, 6):
        for g in stars(d):
            for h in rings(*options(g, pairs, triples)):
                if d == 6:
                    yield g, h, ((),) * d
                else:
                    for rim in product(*outside(g, h)):
                        yield g, h, rim


def reflect(key):
    a, b, l, r, p, q, e, f = key
    return mirror(a), mirror(b), mirror(r), mirror(l), q, p, f, e


def reorder(mask):
    # Reflection swaps the flank bits.
    return (mask & 3) | ((mask & 4) << 1) | ((mask & 8) >> 1)


@cache
def edge(t, a, b, l, r, p, q, e=(), f=()):
    """View the edge as 1 -> 2, and put the lesser list first.

    Input t = 0 or 1 according as we see 2 or 3 from color 1.
    l and r are the stars at the flanks anchored toward this center.
    e and f are exterior lists opposite a four, when used.
    """
    if t:
        key = (
            move(b, 0, 1),
            move(a, 0, 1),
            move(r, 1, 1),
            move(l, -1, 1),
            paint(q, 1),
            paint(p, 1),
            paint(f, 1),
            paint(e, 1),
        )
    else:
        key = a, b, l, r, p, q, e, f
    assert p != q
    if key[4] > key[5]:
        return reflect(key), 1 - t
    return key, t


def tagged(mask, t, reverse):
    """From bits (center,neighbor,left,right) to the canonical edge."""
    if t:
        mask = (mask & 12) | ((mask & 1) << 1) | ((mask & 2) >> 1)
    return reorder(mask) if reverse else mask


def low_edges(g, h, rim):
    p, _m = g
    for t, u in enumerate(h):
        j = (t + 1) % len(h)
        extra = (rim[t - 1], rim[t]) if not u else ()
        yield edge(t % 2, move(g, t), u, h[t - 1], h[j], p[t - 1], p[t], *extra)


def facing(key, odd):
    """Invert the change of center, retaining the incident side order."""
    a, b, l, r, p, q, e, f = key
    if odd:
        assert not b
        return (
            move(r, 1, -1),
            move(a, 0, -1),
            move(l, -1, -1),
            paint(q, -1),
            paint(p, -1),
            paint(f, -1),
            paint(e, -1),
        )
    assert not a
    return l, b, r, p, q, e, f


@cache
def four_neighbors(g):
    h = []
    for t, mark in enumerate(g[1]):
        if mark:
            (only,) = neighbors(g, t)
            h.append(only)
        else:
            h.append(())
    return tuple(h)


@lru_cache(30000)
def partial(g, t, key):
    """View from a high center at a single edge with known flanks."""
    n = len(g[0])
    if key[4] != paint(g[0][t if t % 2 else t - 1], t % 2):
        key = reflect(key)
    l, u, r, p, q, _e, _f = facing(key, t % 2)
    assert p == g[0][t - 1] and q == g[0][t]
    h = list(four_neighbors(g))
    for i, y in ((t - 1, l), (t, u), ((t + 1) % n, r)):
        assert not h[i] or h[i] == y
        h[i] = y
    return g, tuple(h)
