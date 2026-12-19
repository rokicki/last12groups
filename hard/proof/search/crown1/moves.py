"""The only three extra forbidden configurations in the class 1 certificate.

The first star is an eight of color 1, starting toward the adjacent six.
Both stars are read in the same direction, beginning at their common edge.
Alternative faces are four characters each, three vertex names and a label.
"""

from collections import Counter, defaultdict

MOVES = (
    (2, "02103123", "310310", True,
     "32323213112", "8013 8120 2560 2390 3493 4591 5292 67a0 78a3 82a2 26a1"),
    (2, "13012032", "201201", False,
     "323232313112", "9012 9121 5671 2571 23a0 34a3 45a1 52a2 78b1 89b2 92b3 27b0"),
    (3, "01301021", "103030", False,
     "232323212113", "5673 4571 01a1 12a3 23a0 34a1 4ba3 47b2 78b3 89b0 90b3 0ab0")
)


def shift(a, k):
    """Rotate the nonzero colors and labels by k."""
    return (a - 1 + k) % 3 + 1 if a else 0


def entry(i, a):
    return (-1, 1, -5, 5)[shift(a, 1 - i)]


def original(j, u, v, take_four):
    # Center 10 has neighbors 11,0,...,6. Center 11 sees 10,6,...,9,0.
    assert u[0] == v[-1] and u[-1] == v[0]
    k = 1 ^ j
    colors = [k, j, k, j, k, j, k, 1, k, 1, 1, j]
    outer = list(range(10))
    a, b = [11, *range(7), 11], [10, 6, 7, 8, 9, 0, 10]
    faces = [(10, a[t], a[t+1], u[t]) for t in range(8)]
    faces += [(11, b[t], b[t+1], v[t]) for t in range(1, 5)]
    if take_four:
        # Gap 7 at the eight ends at 6. Its fourth triangle is forced.
        faces.append((6, 5, 7, 0))
        outer.remove(6)
    return colors, outer, faces


def disk(colors, outer, faces):
    """Check a connected oriented disk and return its boundary sums and cost."""
    n = len(colors)
    sums = [0] * n
    edges, links = Counter(), [defaultdict(set) for _ in colors]
    zero = 0
    for a, b, c, s in faces:
        assert min(a, b, c) >= 0 and max(a, b, c) < n
        assert 0 <= s < 4 and {colors[a], colors[b], colors[c]} == {1, 2, 3}
        zero += s == 0
        sign = 1 if shift(colors[a], 1) == colors[b] else -1
        for _ in range(3):
            sums[a] += sign * entry(colors[a], s)
            edges[a, b] += 1
            links[a][b].add(c)
            links[a][c].add(b)
            a, b, c = b, c, a

    # Every inner edge occurs once each way. All links are circles or paths.
    assert all(k == 1 for k in edges.values())
    boundary = set(zip(outer, outer[1:] + outer[:1]))
    assert {(a, b) for a, b in edges if (b, a) not in edges} == boundary

    def connected(adj):
        seen = {next(iter(adj))}
        while True:
            larger = seen.union(*(adj[t] for t in seen))
            if larger == seen:
                return len(seen) == len(adj)
            seen = larger

    assert connected({i: links[i].keys() for i in range(n)})
    for i, graph in enumerate(links):
        assert graph and connected(graph)
        deg = [len(x) for x in graph.values()]
        assert set(deg) <= {1, 2}
        assert deg.count(1) == 2 * (i in outer)
        if i not in outer:
            assert sums[i] == 0
    assert n - (len(edges) + len(outer)) // 2 + len(faces) == 1
    return [(colors[i], sums[i]) for i in outer], (zero, len(faces))


def check_moves():
    forbidden = []
    for j, a, b, four, palette, record in MOVES:
        u, v = tuple(map(int, a)), tuple(map(int, b))
        target, cost = disk(*original(j, u, v, four))
        faces = [tuple(int(c, 12) for c in w) for w in record.split()]
        test, reduced = disk(list(map(int, palette)), list(range(len(target))), faces)
        assert test == target and reduced < cost
        print("disk", j, a, b, cost, "->", reduced)
        forbidden.append((j, u, v, four))
    return forbidden


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_moves()
