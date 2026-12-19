"""The affine quotient, four model spheres, and separation of vertices."""

from collections import Counter, defaultdict
from itertools import product


def powers():
    # Polynomial basis modulo 3 and T^6 - T^2 + 1.
    zero = (0,) * 6
    one = (1,) + zero[1:]

    def add(a, b):
        return tuple((u + v) % 3 for u, v in zip(a, b))

    def mul(a, b):
        c = [0] * 11
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for i in range(10, 5, -1):
            c[i - 6] -= c[i]
            c[i - 4] += c[i]
        return tuple(x % 3 for x in c[:6])

    def compose(g, h):
        a, b = g
        c, d = h
        return mul(a, c), add(mul(a, d), b)

    def exp(g, k):
        v = (one, zero)
        for _ in range(k):
            v = compose(v, g)
        return v

    x = ((0, 1, 0, 0, 0, 0), zero)
    y = (exp(x, 9)[0], one)
    z = compose(exp(x, 2), exp(y, 3))
    for a, b, c in [(x, y, z), (y, z, x), (z, x, y)]:
        assert compose(exp(a, 2), exp(b, 3)) == c
        assert exp(a, 52) == (one, zero)
        aa = {exp(a, k) for k in range(52)}
        bb = {exp(b, k) for k in range(52)}
        assert len(aa) == len(bb) == 52
        assert aa & bb == {(one, zero)}
    print("Three cyclic images of order 52, pairwise trivial intersections")
    return compose, tuple(tuple(exp(g, k) for k in range(52)) for g in (x, y, z))


def col(v):
    return v % 3 + 1


def corner(v, label):
    if label == 0:
        return -1
    return (1, -2, 2)[(label - col(v)) % 3]


def disk(r, b, parity, sign):
    # r[i] is on the rim. b[i] lies inside, next to r[i] r[i+1].
    out = []
    for i in range(6):
        out.append((sign, 0, (r[i], r[(i + 1) % 6], b[i])))
    for i in range(6):
        out.append((-sign, col(r[i]), (r[i], b[i - 1], b[i])))
    for i in range(1 - parity, 6, 2):
        out.append((sign, col(b[i]), (b[i - 1], b[i], b[(i + 1) % 6])))
    out.append((-sign, 0, tuple(b[parity::2])))
    return out


def sphere(p, q):
    r = list(range(6))
    b = [6 + (i - 1) % 6 for i in range(6)]
    a = [12 + (i - 1) % 6 for i in range(6)]
    c = [18 + (i - 2) % 6 for i in range(6)]
    out = disk(r, b, p, 1)
    for i in range(6):
        j = (i + 1) % 6
        out.append((-1, col(r[j]), (r[i], r[j], a[i])))
    for i in range(6):
        out.append((1, col(r[i - 1]), (a[i - 1], a[i], r[i])))
    return out + disk(a, c, q, -1)


def inspect(faces, closed):
    triangles = set()
    adj = defaultdict(list)
    links = defaultdict(lambda: defaultdict(set))
    values = Counter()
    degree = Counter()
    for sign, label, t in faces:
        assert sorted(map(col, t)) == [1, 2, 3]
        triangles.add(tuple(sorted(t)))
        for i, u in enumerate(t):
            v, w = t[i - 1], t[(i + 1) % 3]
            links[u][v].add(w)
            links[u][w].add(v)
            values[u] += sign * corner(u, label)
            degree[u] += 1
            adj[tuple(sorted((u, w)))].append(sign)
    assert len(faces) == len(triangles)
    assert len(links) - len(adj) + len(faces) == 1 + int(closed)
    boundary = {e for e, a in adj.items() if len(a) == 1}
    assert (not boundary) == closed
    assert all(len(z) == 1 or sorted(z) == [-1, 1] for z in adj.values())

    def connected(graph):
        seen = set()
        stack = [next(iter(graph))]
        while stack:
            u = stack.pop()
            if u not in seen:
                seen.add(u)
                stack.extend(graph[u])
        assert seen == set(graph)

    connected(links)
    rim = {u for e in boundary for u in e}
    for u, link in links.items():
        connected(link)
        lengths = list(map(len, link.values()))
        assert set(lengths) <= {1, 2}
        assert lengths.count(1) == 2 * int(u in rim)
        if u not in rim:
            assert values[u] == 0
    return boundary, values, degree


ROWS = ((0, 0, 0), (2, 3, -1), (-1, 2, 3), (3, -1, 2))


def injective(faces, compose, cyclic):
    """Use affine cosets to separate the 24 vertices."""

    def edge(v, w):
        return tuple(sorted((v, w)))

    a, b, _c = faces[0][2]
    elements = {edge(a, b): cyclic[0][0]}
    while True:
        old = len(elements)
        for _, s, tri in faces:
            x, y, z = sorted(tri, key=col)
            for i, u, v, w in ((0, z, x, y), (1, x, y, z), (2, y, z, x)):
                if edge(u, v) in elements:
                    g = compose(elements[edge(u, v)], cyclic[i][ROWS[s][i]])
                    assert elements.setdefault(edge(v, w), g) == g
        if len(elements) == old:
            break
    assert len(elements) == 66
    images = {}
    for pair, g in elements.items():
        for v in pair:
            if v not in images:
                images[v] = col(v), frozenset(compose(g, a) for a in cyclic[col(v) - 1])
            assert g in images[v][1]
    assert len(images) == len(set(images.values())) == 24


def check_models():
    compose, cyclic = powers()
    for p, q in product((0, 1), repeat=2):
        f = sphere(p, q)
        assert len(f) == 44 and sum(x == 0 for s, x, t in f) == 14
        inspect(f, True)
        injective(f, compose, cyclic)
    print("All model spheres separate 24 vertices", flush=True)
