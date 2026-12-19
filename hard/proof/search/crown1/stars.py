"""Local possibilities at one vertex, in the ambient color coordinates.

A star is (P, M). P[t] is the sorted tuple of possible labels on face t,
retaining repetitions. M[t] marks a four at gap t just before face t.
Reverse means reflect in gap zero. The empty star () stands for a high
neighbor whose cyclic list is unknown.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import product

from moves import entry, shift

cache = lru_cache(maxsize=None)
HIGH = (0, -1, -3)
FORBIDDEN = []


def rotate(a, k):
    k %= len(a)
    return a[k:] + a[:k]


@cache
def turn(a, k):
    return tuple(sorted(shift(v, k) for v in a))


@cache
def anchor(g, t=0, k=0):
    """Start at gap t and rotate all the nonzero colors/labels by k."""
    if not g:
        return ()
    p, m = g
    return tuple(turn(a, k) for a in rotate(p, t)), rotate(m, t)


@cache
def reflect(g):
    if not g:
        return ()
    p, m = g
    return p[::-1], m[:1] + m[:0:-1]


def reduced(n, i):
    """Labeled, oriented lists with sum zero at a vertex of color i."""
    weights = [entry(i, a) for a in range(4)]

    def walk(word, total):
        left = n - len(word)
        if not left:
            if total == 0 and word[-1] != word[0]:
                yield word
            return
        for a, weight in enumerate(weights):
            if word and word[-1] == a:
                continue
            nxt = total + (weight if left % 2 == 0 else -weight)
            if abs(nxt) <= 5 * (left - 1):
                yield from walk(word + (a,), nxt)

    yield from walk((), 0)


def other(i, j, t):
    return (i ^ j) if t % 2 else j


def four(i, j, word):
    """Classify a four. At its own color the nontrivial flip adds i by XOR."""
    assert len(word) == 4 and sorted(word) == list(range(4))
    kind = {word[t-1] ^ a ^ other(i, j, t) for t, a in enumerate(word)}
    assert kind in ({0}, {i})
    flip = tuple(a ^ next(iter(kind)) for a in word)
    assert sorted(flip) == list(range(4))
    assert sum((-1)**t * entry(i, a) for t, a in enumerate(flip)) == 0
    for t, a in enumerate(word):
        k = other(i, j, t)
        assert (flip[t-1], flip[t]) == (a ^ k, word[t-1] ^ k)
        assert entry(k, a) - entry(k, word[t-1]) == (
            entry(k, flip[t]) - entry(k, flip[t-1]))
        # A second four across this gap would be forced to be D.
        # Its flip makes the list at the original four unreduced.
        d = word[t-1] ^ a
        if d in (i, i ^ k):
            assert d == i ^ k
            assert word[t-2] == (word[t-1] ^ k) or word[(t+1) % 4] == (a ^ k)
    return tuple(tuple(sorted(pair)) for pair in zip(word, flip)), (0,) * 4


def markings(i, j, word):
    n = len(word)
    allowed = [t for t, a in enumerate(word)
               if a ^ word[t-1] in (i, i ^ other(i, j, t))]
    for choices in product((0, 1), repeat=len(allowed)):
        m = [0] * n
        for t, chosen in zip(allowed, choices):
            m[t] = chosen
        if any(m[t-1] and m[t] for t in allowed):
            continue
        p = [(a,) for a in word]
        for t in allowed:
            if m[t]:
                a, b = word[t-1], word[t]
                p[t-1] = tuple(sorted((a, b ^ i)))
                p[t] = tuple(sorted((b, a ^ i)))
        if all(m[t] or set(p[t-1]).isdisjoint(p[t]) for t in range(n)):
            yield tuple(p), tuple(m)


def stars(n, i=1, j=2, canonical=True):
    """All marks and flips. Optionally quotient by color-preserving symmetries."""
    seen = set()
    for word in reduced(n, i):
        candidates = (four(i, j, word),) if n == 4 else markings(i, j, word)
        for g in candidates:
            if g in seen:
                continue
            if canonical:
                for h in g, reflect(g):
                    for t in range(0, n, 2):
                        seen.add(anchor(h, t))
            else:
                seen.add(g)
            yield g


def role(g):
    """Tags 0 and -1 at eights and tens, 1 at sixes."""
    p, m = g
    if len(p) == 6:
        return 1
    assert len(p) in (8, 10)
    # Twice the alternating displacement using the flip-average per face.
    d = sum((-1)**t * (2 // len(a)) * (a.count(1) - a.count(0))
            for t, a in enumerate(p))
    return -1 if d else 0


@cache
def observed(j):
    """View a four or six of color j from a vertex of color 1."""
    out = defaultdict(set)
    for n in (4, 6):
        for g in stars(n, j, 1, False):
            p, m = g
            out[n == 4, m[0], m[1], m[-1], p[0], p[-1]].add(g)
    return {k: tuple(sorted(v)) for k, v in out.items()}


def fits(g, i, j, word):
    """Test whether a given reading is attainable by flipping marked neighbors."""
    p, m = g
    if any(a not in b for a, b in zip(word, p)):
        return False
    return all(not mark or (word[t-1] ^ word[t]) ==
               (i if p[t][0] == p[t][1] else i ^ other(i, j, t))
               for t, mark in enumerate(m))


def excluded(g, t, h):
    if len(g[0]) != 8 or not h or len(h[0]) != 6:
        return False
    a = anchor(g, t)
    for j, u, v, four_needed in FORBIDDEN:
        if j != 2 + t % 2:
            continue
        for b, c in ((a, h), (reflect(a), reflect(h))):
            if four_needed and not b[1][-1]:
                continue
            if fits(b, 1, j, u) and fits(c, j, 1, v):
                return True
    return False


def choices(g, t):
    p, m = g
    n = len(p)
    key = m[t], n == 4, m[t-1], m[(t+1) % n], p[t-1], p[t]
    for h in observed(2 + t % 2).get(key, ()):
        if not excluded(g, t, h):
            yield h, 1
    if not m[t]:
        for tag in HIGH:
            yield (), tag


def cap(s, rim, count):
    """A legal plain face must pass the octahedron test."""
    if all((s ^ j) in a for j, a in enumerate(rim, 1)):
        return count <= sum(len(a) == 2 for a in rim)
    return True


@cache
def compatible(parity, center_six, before, middle, after, h, k):
    """Neighbor stars h and k are anchored back towards the center.

    Their shared edge has exterior list f. Check agreement on f and its
    far vertex. In each visible plain triangle with no protected edge
    apply the octahedron test, using a lower bound on the six count.
    """
    if not h and not k:
        return True
    if h and k:
        if h[0][-2] != k[0][1] or h[1][-2] != k[1][2]:
            return False
    f = h[0][-2] if h else k[0][1]
    if not (h and len(h[0]) == 4 or k and len(k[0]) == 4):
        if not set(f).isdisjoint(middle):
            return False
    if len(middle) == 1:
        rim = (f, before, after) if parity else (f, after, before)
        if not cap(middle[0], rim, center_six + bool(h) + bool(k)):
            return False
    if len(f) == 1 and h and k:
        assert len(h[0]) == len(k[0]) == 6
        rim = (middle, h[0][-3], k[0][2]) if parity else (middle, k[0][2], h[0][-3])
        if not cap(f[0], rim, 2):
            return False
    return True


def options(g):
    """At each gap list the possibilities and compatible next indices."""
    p, m = g
    n = len(p)
    candidates = [list(choices(g, i)) for i in range(n)]
    allowed = []
    for i in range(n):
        u = (i+1) % n
        allowed.append([[r for r, (k, _) in enumerate(candidates[u])
                         if compatible(i % 2, n == 6, p[i-1], p[i], p[u], h, k)]
                        for h, _ in candidates[i]])
    return candidates, allowed
