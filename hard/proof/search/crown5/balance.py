"""Local conservation of the payments. All arithmetic uses integers."""

from collections import defaultdict

from consistency import Neighbors
from groups import meets
from local5 import partial
from match import Clash, combined
from space import exterior
from stars import degree


def check_corners(x):
    p = x.p
    left, right = defaultdict(set), defaultdict(set)
    for a, b in x.corners:
        right[a].add(b)
        left[b].add(a)
    cnt = 0
    for a, b in x.corners:
        v = p.angle.get((a, b), 0)
        if v < 0:
            for c in right[b] & left[a]:
                total = v + p.angle.get((b, c), 0) + p.angle.get((c, a), 0)
                assert total >= 0, (a, b, c, total)
                cnt += 1
    print("Triangle tests", cnt, flush=True)

    cnt = 0
    for y in p.focus:
        a, b, l, r = x.space.keys[y // 16][:4]
        assert min(degree(a), degree(b)) > 4 and degree(l) == degree(r) == 4
        for i, j in x.slots[y]:
            for u, v in x.slots[-y]:
                fee = p.band.get((y, i, j), 0) + p.band.get((-y, u, v), 0)
                for s, t in ((u, v), (v, u)):
                    if (s, i) in x.corners and (t, j) in x.corners:
                        total = fee + p.apex.get((s, i), 0) + p.apex.get((t, j), 0)
                        assert total >= 0, (y, i, j, u, v, total)
                        cnt += 1
    print("Double-four tests", cnt, flush=True)


def check_edges(x, low_rows, high_rows):
    p, s = x.p, x.space
    N = Neighbors(s.records, s.raw, set(range(len(s.records))) - p.skips)
    assert not N.verify(p.bans)
    uses = defaultdict(list)
    for q in {q for q, W in low_rows if len(q) > 1}:
        for a, t in exterior(len(q)):
            uses[q[a], t].append((q, a))

    def ruled_out(a, b):
        i, t, grouped = a
        j, u, g = b
        if (a[:2], b[:2]) in N.bans:
            return True
        if not grouped:
            return g and ruled_out(b, a)
        assert uses[i, t]
        return all(not meets(s.records, q, k, t, j, u) for q, k in uses[i, t])

    def cost(a):
        return p.extra(*a)

    H, L = x.hsites, x.low_sites
    nlow, nhigh = 0, 0
    for e, U in L.items():
        if -e in L:
            assert -e not in H
            if e < 0:
                continue
            V = L[-e]
            if min(map(cost, U)) + min(map(cost, V)) >= 0:
                continue
            for a in U:
                for b in V:
                    if cost(a) + cost(b) < 0:
                        assert ruled_out(a, b), (e, a, b)
                        nlow += 1
        else:
            V = H[-e]
            assert V
            m = min(cost(a) for a in U)
            for j, u in V:
                w = p.upper(j, u, abs(e))
                if w + m >= 0:
                    continue
                assert j >= 0
                for i, t, g in U:
                    if w + cost((i, t, g)) >= 0:
                        continue
                    center = high_rows[j][0]
                    view = partial(center, u, s.keys[abs(e)])
                    try:
                        assert combined(s.records[i], t, view, u), (i, t, j, u, e)
                    except Clash:
                        pass
                    nhigh += 1
    assert all(-e in L for e in H)
    print("Edge tests", nlow, nhigh, flush=True)
    x.verify_rim()
