"""Marked vertex stars and elementary tests for the class 5 certificate."""

from collections import defaultdict
from functools import cache
from itertools import product


def turn(x, r=1):
    """Cycle the three colors, fixing the fourth label 0."""
    return 1 + (x + r - 1) % 3 if x else 0


def after(t):
    """Color at gap t of a star in standard position."""
    return 2 + (t % 2)


def weight(i, a):
    return (-1, 1, -2, 2)[turn(a, 1 - i)]


def total(i, labels):
    return sum((-1) ** j * weight(i, a) for j, a in enumerate(labels))


def rotate(v, t):
    return v[t:] + v[:t]


@cache
def paint(p, r):
    return tuple(sorted(turn(a, r) for a in p))


@cache
def move(g, t=0, r=0):
    if not g:
        return ()
    p, m = g
    if r:
        p = tuple(paint(x, r) for x in p)
    return rotate(p, t), rotate(m, t)


@cache
def mirror(g):
    """Reflect in gap 0."""
    if not g:
        return ()
    p, m = g
    return p[::-1], m[:1] + m[:0:-1]


def orbit(g):
    for u in (g, mirror(g)):
        for t in range(0, len(u[0]), 2):
            yield move(u, t)


def mark(w, i, j, m):
    """i = center, j = color at gap 0. Record all independent flips."""
    n = len(w)
    assert n == len(m)
    if n == 4:
        if any(m) or len(set(w)) != 4:
            return None
        for k in (0, i):
            if all((w[t - 1] ^ w[t]) == j ^ ((t % 2) * i) ^ k for t in range(4)):
                return tuple(tuple(sorted((a, a ^ k))) for a in w), m
        return None
    p = [(x,) for x in w]
    for t, four in enumerate(m):
        if four:
            if m[t - 1]:
                return None
            y = j ^ ((t % 2) * i)
            a, b = w[t - 1], w[t]
            if a ^ b not in (i, i ^ y):
                return None
            p[t - 1] = tuple(sorted((a, b ^ i)))
            p[t] = tuple(sorted((b, a ^ i)))
    if any(not m[t] and set(p[t - 1]).intersection(p[t]) for t in range(n)):
        return None
    return tuple(p), m


@cache
def readings(g, i, j):
    p, m = g
    return tuple(w for w in product(*(sorted(set(a)) for a in p)) if mark(w, i, j, m) == g)


def words(n):
    """Reduced actual readings before marking, in standard position."""

    def grow(u, s):
        t = len(u)
        if abs(s) > 2 * (n - t):
            return
        if t == n:
            # Choose an even rotation and reflection for the unmarked word.
            if u[0] != u[-1] and u == min(
                rotate(a, j) for a in (u, u[::-1]) for j in range(0, n, 2)
            ):
                yield u
            return
        for a in range(4):
            if not u or (u[0] <= a and a != u[-1]):
                yield from grow(u + (a,), s + (-1) ** t * weight(1, a))

    yield from grow((), 0)


@cache
def stars(n):
    result = set()
    masks = [
        m for m in product((0, 1), repeat=n) if all(not (m[t - 1] and m[t]) for t in range(n))
    ]
    for w in words(n):
        for m in masks:
            g = mark(w, 1, 2, m)
            if g is not None:
                result.add(min(orbit(g)))
    return tuple(sorted(result))


@cache
def splits(g):
    """Zero sectors. None excludes the center, else a list of end pairs."""
    p, m = g
    n = len(p)
    ends = set()
    for w in readings(g, 1, 2):
        for a in range(n):
            s = 0
            for h in range(2, n - 3, 2):
                b = (a + h) % n
                s += weight(1, w[b - 2]) - weight(1, w[b - 1])
                if s or h == 2:
                    continue
                if w[a] == w[b - 1] or w[b] == w[a - 1]:
                    return None
                if h == 4 and any(m[(a + j) % n] for j in (1, 2, 3)):
                    return None
                if (h == 4) + (n - h == 4) > m[a] + m[b]:
                    return None
                ends.add(tuple(sorted((a, b))))
    return sorted(ends)


def improves(n, h, u, v):
    """Compare counts of fours, sixes, eights after the split.

    An unspecified high vertex is counted as an eight when lost.
    """
    for k in (4, 6, 8):
        gain = (h == k) + (n - h == k) + (u + v == k)
        loss = (n == k) + (u == k) + (v == k)
        if gain != loss:
            return gain > loss
    return False


def degree(g):
    return len(g[0]) if g else 8


@cache
def catalog():
    table = defaultdict(set)
    # Neighbor y = 2 or 3 reads at its gap toward color 1.
    for y in (2, 3):
        for n in (4, 6):
            for g in stars(n):
                for u in orbit(g):
                    v = move(u, int(y == 2), y - 1)
                    p, m = v
                    table[y, n == 4, m[0], m[1], m[-1], p[0], p[-1]].add(v)
    return {k: tuple(sorted(v)) for k, v in table.items()}


def neighbors(g, t):
    p, m = g
    key = (after(t), m[t], len(p) == 4, m[t - 1], m[(t + 1) % len(p)], p[t - 1], p[t])
    choices = catalog().get(key, ())
    return choices if m[t] else ((),) + choices


def octahedron(p, a, b, c, sixes):
    """Octahedron test for a plain triangle, using a lower bound on sixes."""
    n4 = sum(len(x) == 2 for x in (a, b, c))
    return (
        len(p) == 1 and sixes > n4 and all((p[0] ^ i) in x for i, x in enumerate((a, b, c), 1))
    )


@cache
def across(t, n, a, p, b, u, v):
    """Check the two stars on the rim edge opposite the center."""
    if not (u or v):
        return True
    if u and v and (u[0][-2] != v[0][1] or u[1][-2] != v[1][2]):
        return False
    q = u[0][-2] if u else v[0][1]
    if min(degree(u), degree(v)) > 4 and set(p).intersection(q):
        return False
    if t:
        a, b = b, a
    if octahedron(p, q, b, a, (n == 6) + bool(u) + bool(v)):
        return False
    if u and v:
        r, s = u[0][-3], v[0][2]
        if t:
            r, s = s, r
        if octahedron(q, p, s, r, 2):
            return False
    return True


def outside(g, h):
    """Choices for the other label list across each rim edge of a four."""
    for t, p in enumerate(g[0]):
        u, v = h[t], h[(t + 1) % 4]
        if u or v:
            yield (u[0][-2] if u else v[0][1],)
            continue
        possible = [(a,) for a in range(4)]
        possible += [(a, a) for a in range(4)]
        possible += [(0, 1), (2, 3)]
        yield tuple(q for q in possible if set(p).isdisjoint(q))


if __name__ == "__main__":
    for n in (4, 6, 8, 10):
        base = stars(n)
        print(n, len(base), sum(splits(g) is not None for g in base))
