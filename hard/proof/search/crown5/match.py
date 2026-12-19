"""Local tests using a tree of matching triangles in a 44-face sphere."""

from functools import lru_cache
from itertools import product

from affine5 import col, sphere
from stars import after, turn


def model(p, q):
    faces = sphere(p, q)
    edge = {}
    out = [[-1, -1, -1] for f in faces]
    for i, (_, x, v) in enumerate(faces):
        a, b, c = sorted(v, key=col)
        for k, side in enumerate(((b, c), (a, c), (a, b))):
            if side in edge:
                j = edge.pop(side)
                out[i][k] = j
                out[j][k] = i
            else:
                edge[side] = i
    assert not edge and min(min(t) for t in out) >= 0
    return tuple(x for _, x, v in faces), tuple(map(tuple, out))


MODELS = [model(p, q) for p, q in product((0, 1), repeat=2)]


class Clash(Exception):
    pass


class View:
    """Partial dual graph. A known triangle has only one neighbor per side."""

    def __init__(self):
        self.parent = []
        self.arcs = []
        self.labels = []

    def new(self, x):
        i = len(self.parent)
        self.parent.append(i)
        self.labels.append(x)
        self.arcs.append([-1, -1, -1])
        return i

    def find(self, i):
        while self.parent[i] != i:
            i = self.parent[i]
        return i

    def join(self, x, y):
        todo = [(x, y)]
        while todo:
            i, j = todo.pop()
            a, b = self.find(i), self.find(j)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            self.parent[b] = a
            if self.labels[b] != self.labels[a]:
                raise Clash
            for k, v in enumerate(self.arcs[b]):
                if v < 0:
                    continue
                u = self.arcs[a][k]
                if u < 0:
                    self.arcs[a][k] = v
                else:
                    todo.append((u, v))

    def fan(self, i, j, p):
        # Color i, starting at gap toward j.
        f = tuple(self.new(x) for x in p)
        for t, x in enumerate(f):
            k = (i ^ j if t % 2 == 0 else j) - 1
            self.arcs[x][k] = f[t - 1]
            self.arcs[f[t - 1]][k] = x
        return f

    def star(self, i, j, g):
        p, m = g
        f = self.fan(i, j, p)
        for t, marked in enumerate(m):
            if marked:
                k = j if t % 2 == 0 else i ^ j
                a, b = p[t - 1], p[t]
                # At this four, opposite labels differ by k.
                q = (a, tuple(sorted(z ^ k for z in b)), tuple(sorted(z ^ k for z in a)), b)
                v = self.fan(k, i, q)
                self.join(f[t - 1], v[0])
                self.join(f[t], v[3])
        return f

    def around(self, g, h):
        f = self.star(1, 2, g)
        for t, u in enumerate(h):
            if u:
                v = self.star(after(t), 1, u)
                self.join(f[t - 1], v[0])
                self.join(f[t], v[-1])
        return f

    def graph(self):
        live = [i for i, x in enumerate(self.parent) if i == x]
        idx = {i: k for k, i in enumerate(live)}
        labels = tuple(self.labels[i] for i in live)
        links = tuple(
            tuple(-1 if u < 0 else idx[self.find(u)] for u in self.arcs[i]) for i in live
        )
        return labels, links, tuple(idx[self.find(i)] for i in range(len(self.parent)))

    def append(self, graph, r):
        labels, links = graph
        n = len(self.parent)
        for i, x in enumerate(labels):
            j = self.new(tuple(sorted(turn(z, r) for z in x)))
            for k, v in enumerate(links[i]):
                if v >= 0:
                    self.arcs[j][(k + r) % 3] = n + v
        return n


@lru_cache(32000)
def neighborhood(g, h):
    v = View()
    f = v.around(g, h)
    labels, links, who = v.graph()
    return (labels, links), tuple(who[i] for i in f)


def tree(graph, root=None):
    """Match along a tree. Add each model triangle at most once."""
    labels, links = graph
    fixed = [p[0] if p[0] == p[-1] else -1 for p in labels]
    if sum(a >= 0 for a in fixed) < 22:
        return False
    initial = range(len(fixed)) if root is None else (root,)
    for s, d in MODELS:
        for start in initial:
            x = fixed[start]
            if x < 0:
                continue
            for j, y in enumerate(s):
                if y != x:
                    continue
                seen = {j}
                bfs = [(start, j)]
                zeros = int(y == 0)
                for a, b in bfs:
                    for u, v in zip(links[a], d[b]):
                        if u >= 0 and v not in seen and fixed[u] == s[v]:
                            seen.add(v)
                            bfs.append((u, v))
                            zeros += s[v] == 0
                if len(seen) > 22 or (len(seen) == 22 and zeros < 7):
                    return True
    return False


def combined(left, t, right, k):
    # Opposite ends of the same spoke. In both views use 1 -> 2.
    a, f = neighborhood(*left)
    b, g = neighborhood(*right)
    u = f[t] if t % 2 == 0 else f[t - 1]
    w = g[k] if k % 2 == 0 else g[k - 1]
    v = View()
    i = v.append(a, t % 2) + u
    j = v.append(b, k % 2) + w
    # Identify the incident faces by their disjoint label lists.
    if v.labels[i] != v.labels[j]:
        j = v.arcs[j][2]
        assert j >= 0
    try:
        v.join(i, j)
    except Clash:
        return True
    labels, links, who = v.graph()
    return tree((labels, links), who[i])
