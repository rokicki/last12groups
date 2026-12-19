"""Spokes, the degree tags, and all low-center candidates."""

from functools import cache
from itertools import product

from groups import forbidden, groups, links
from local5 import low, low_edges, reflect, tagged
from stars import catalog, degree, mirror


def high_pairs():
    """All edges with two high ends. Both flanks may be unknown."""
    # Color 3 faces the tail (color 1) in gap 0. Gap -1 faces the head.
    possible = {((), (x,)) for x in range(4)}
    for u in FLANKS:
        p, m = u
        if not m[0] and not m[-1]:
            possible.add((u, p[-1]))
    for (l, p), (r, q) in product(possible, repeat=2):
        if p < q and set(p).isdisjoint(q):
            yield (), (), l, mirror(r), p, q, (), ()


FLANKS = {u for k, U in catalog().items() if k[0] == 3 for u in U}


def blocked(key):
    """Apply the octahedron move with degree tags, also on its reflection.

    Return -1 if impossible, or the bits which must include a degree
    at least ten when the counts of fours are equal.
    """
    ans = 0
    for a, b, c, d, p, q, e, f in (key, reflect(key)):
        if len(p) != 1:
            continue
        l = b[0][1] if b else c[0][-2] if c else ()
        r = a[0][-2] if a else c[0][0] if c else ()
        if not (l and r):
            continue
        n = sum(degree(x) == 6 for x in (a, b, c))
        k = sum(len(x) == 2 for x in (l, r, q))
        if not all((p[0] ^ i) in x for i, x in enumerate((l, r, q), 1)):
            continue
        if n > k:
            return -1
        if n == k and not d:
            ans = sum(1 << i for i, x in enumerate(key[:2]) if not x)
            if not c:
                ans += 4 if p == key[4] else 8
            assert ans != 0
    return ans


class Space:
    def __init__(self, pairs, triples):
        self.pairs, self.triples = pairs, triples
        self.records = []
        all_keys = set(high_pairs())
        rows = []
        for g, h, rim in low(pairs, triples):
            self.records.append((g, h))
            row = tuple(low_edges(g, h, rim))
            rows.append(row)
            all_keys.update(k for k, s in row)
        self.keys = [None] + sorted(all_keys)
        self.id = {k: i for i, k in enumerate(self.keys)}
        self.codes = len(self.keys) * 16
        self.ban = [0] + [blocked(k) for k in self.keys[1:]]
        self.raw = [
            tuple((-1) ** t * self.id[k] for t, (k, f) in enumerate(row)) for row in rows
        ]
        self.reversed = [tuple(f for k, f in row) for row in rows]

    def variants(self, i):
        _g, h = self.records[i]
        d = len(h)
        rev = self.reversed[i]
        masks = [(0,) if x else (0, 1) for x in h]
        for tag in product(*masks):
            row = []
            for t, w in enumerate(self.raw[i]):
                b = 2 * tag[t] + 4 * tag[t - 1] + 8 * tag[(t + 1) % d]
                m = tagged(b, t % 2, rev[t])
                k = self.ban[abs(w)]
                if k and (k < 0 or not (k & m)):
                    break
                row.append(w * 16 + (m if w > 0 else -m))
            else:
                yield tuple(row)

    def assemble(self, group):
        """All compatible tag assignments, including the internal spokes."""
        if len(group) == 1:
            for row in self.variants(group[0]):
                yield (row,)
            return
        tests = [[] for i in group]
        for (i, t), (j, u) in links(len(group)):
            if i < j:
                tests[j].append((u, i, t))
            else:
                tests[i].append((t, j, u))
        choices = [list(self.variants(i)) for i in group]

        def grow(a):
            j = len(a)
            if j == len(group):
                yield a
                return
            for v in choices[j]:
                if all(v[u] == -a[i][t] for u, i, t in tests[j]):
                    yield from grow(a + (v,))

        yield from grow(())

    def low_table(self, exclude):
        for i in exclude:
            assert forbidden(self.records, (i,))
        for q in groups(self.records, self.raw):
            if any(i in exclude for i in q):
                continue
            if len(q) > 1 and forbidden(self.records, q):
                continue
            for rows in self.assemble(q):
                yield q, rows


@cache
def exterior(size):
    if size == 1:
        return None
    inside = {e for pair in links(size) for e in pair}
    return [
        (j, t)
        for j in range(size)
        for t in range(6 if j < (2 if size == 3 else 3) else 4)
        if (j, t) not in inside
    ]


def boundary(q, rows):
    if len(rows) == 1:
        return rows[0]
    return tuple(rows[j][t] for j, t in exterior(len(rows)))
