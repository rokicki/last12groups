"""Check explicit paired-star and triangular-star disk replacements."""

import json
from collections import Counter, defaultdict
from pathlib import Path

from stars import mark, total, turn, weight


def signature(colors, triangles, rim):
    """Check an oriented disk, then return its boundary data and costs."""
    assert len(set(rim)) == len(rim) >= 3
    assert len(triangles) == 2 * len(colors) - len(rim) - 2
    sectors = defaultdict(dict)
    sums, sizes = Counter(), Counter()
    zeros = 0
    for a, b, c, x in triangles:
        assert 0 <= x < 4 and {colors[v] for v in (a, b, c)} == {1, 2, 3}
        zeros += x == 0
        sign = 1 if turn(colors[a]) == colors[b] else -1
        for v, u, w in ((a, b, c), (b, c, a), (c, a, b)):
            assert u not in sectors[v]
            sectors[v][u] = w
            sizes[v] += 1
            sums[v] += sign * weight(colors[v], x)
    assert set(sectors) == set(colors)
    # At a rim vertex the link runs from the next to the previous vertex.
    # At an interior vertex it is a single cycle.
    fours = 0
    for v, row in sectors.items():
        if v in rim:
            k = rim.index(v)
            start, end = rim[(k + 1) % len(rim)], rim[k - 1]
            assert end not in row
        else:
            assert sums[v] == 0
            start = end = next(iter(row))
            fours += sizes[v] == 4
        u = start
        while row:
            u = row.pop(u)
        assert u == end
    seen = {rim[0]}
    for _ in range(len(colors)):
        for a, b, c, x in triangles:
            if a in seen or b in seen or c in seen:
                seen.update((a, b, c))
    assert seen == set(colors)
    return (
        tuple(colors[v] for v in rim),
        tuple(sums[v] for v in rim),
        len(triangles),
        zeros,
        fours,
        tuple(sizes[v] for v in rim),
    )


def original(centers, words, marks, extend):
    """Union of the indicated stars. Rim indices start at zero."""
    count = len(words)
    assert len(centers) == count == len(marks) in (2, 3)
    assert len(set(centers)) == count
    assert count == 2 or tuple(centers) == (1, 2, 3)
    centers = tuple(centers)
    lengths = [len(w) for w in words]
    n = sum(x - count for x in lengths)
    rim = list(range(n))
    colors = {n + t: i for t, i in enumerate(centers)}
    isfour = {n + t: int(lengths[t] == 4) for t in range(count)}
    cells = {}
    stars = []
    pos = 0
    for t, (i, w, m) in enumerate(zip(centers, words, marks)):
        j = centers[(t + 1) % count]
        assert len(w) >= 4 and len(w) % 2 == 0 and total(i, w) == 0
        g = mark(w, i, j, m)
        assert g
        stars.append(g)
        links = [n + (t + s) % count for s in range(1, count)]
        links += [k % n for k in range(pos, pos + len(w) - count + 1)]
        pos += len(w) - count
        for k, x in enumerate(w):
            a, b = links[k], links[(k + 1) % len(w)]
            y = j ^ ((k % 2) * i)
            assert colors.setdefault(a, y) == y
            assert isfour.setdefault(a, m[k]) == m[k]
            face = n + t, a, b
            face = min(face, (a, b, n + t), (b, n + t, a))
            assert cells.setdefault(face, x) == x
    assert len(cells) == n + 2 * count - 2
    # The extension adds the full star at some marked boundary vertices.
    extra = set(extend)
    assert not extra or count == 2
    assert extra <= set(rim)
    assert all(isfour[v] and (v + 1) % n not in extra for v in extra)
    border = []
    for v in rim:
        if v not in extra:
            border.append(v)
            continue
        chain = {}
        for f, x in cells.items():
            if v in f:
                k = f.index(v)
                chain[f[k - 2]] = (f[k - 1], x)
        nxt, prev = (v + 1) % n, (v - 1) % n
        u = nxt
        labels = []
        while chain:
            u, x = chain.pop(u)
            labels.append(x)
        assert u == prev and len(labels) in (2, 3)
        # Opposite labels in a four differ by its color.
        if len(labels) == 2:
            a = len(colors)
            colors[a] = colors[v] ^ colors[prev]
            isfour[a] = 0
            border.append(a)
            cells[v, prev, a] = labels[0] ^ colors[v]
            cells[v, a, nxt] = labels[1] ^ colors[v]
        else:
            cells[v, prev, nxt] = labels[1] ^ colors[v]
    old = signature(colors, [(*f, x) for f, x in cells.items()], border)
    marked = tuple(isfour[v] for v in border)
    key = centers + tuple(stars) if count == 2 else tuple(stars)
    return key, old, marked


def verify(data):
    centers, txt, flags, extra, inside, faces = data
    words = [tuple(map(int, w)) for w in txt]
    marks = [tuple(map(int, w)) for w in flags]
    key, old, marked = original(centers, words, marks, extra)
    c, b, area, zeros, fours, d = old
    colors = dict(enumerate(c + tuple(inside)))
    c1, b1, a, z, h, e = signature(colors, faces, list(range(len(c))))
    assert c1 == c and b1 == b
    lost = sum(x and j > i for x, i, j in zip(marked, d, e))
    assert (a, -z, -h + lost) < (area, -zeros, -fours)
    kind = "area" if a < area else "zeros" if z > zeros else "fours"
    return key, kind


def replacements(path):
    pairs, triples = set(), set()
    totals = Counter()
    with open(path, "r", encoding="ascii") as f:
        for line in f:
            key, kind = verify(json.loads(line))
            (pairs if len(key) == 4 else triples).add(key)
            totals[len(key), kind] += 1
    print("Disk changes", len(pairs), len(triples), totals, flush=True)
    return pairs, triples


if __name__ == "__main__":
    replacements(Path(__file__).with_name("disks.txt"))
