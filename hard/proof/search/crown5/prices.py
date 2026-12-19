"""Read integer transfers and check expenses at the small vertices."""

from collections import defaultdict

from groups import links, meets, rim
from space import exterior


def corner(x, y):
    assert x * y < 0
    return (-x, y) if x < 0 else (-y, x)


def band_key(u, v, w):
    a, b = abs(u), abs(w)
    return (v, a, b) if a < b else (v, b, a)


class Prices:
    def __init__(self, path):
        tables = defaultdict(dict)
        with open(path, "r", encoding="ascii") as f:
            self.unit = int(next(f))
            assert self.unit > 0
            for line in f:
                if line[0].isalpha():
                    name = line.strip()
                    continue
                data = tuple(map(int, line.split()))
                if name in ("skip", "ban", "except"):
                    k, v = data, 1
                else:
                    k, v = data[:-1], data[-1]
                if len(k) == 1:
                    k = k[0]
                assert k not in tables[name]
                tables[name][k] = v
        self.skips = set(tables["skip"])
        self.bans = [((a, t), (b, j)) for a, t, b, j in tables["ban"]]
        self.edge = tables["edge"]
        self.low = tables["low"]
        self.single = tables["single"]
        self.member = tables["member"]
        self.rim = tables["rim"]
        self.omit = {(i, min(t, j), max(t, j)) for i, t, j in tables["except"]}
        self.high = tables["high"]
        self.special = tables["special"]
        self.angle = tables["angle"]
        self.apex = tables["apex"]
        self.band = tables["band"]
        self.focus = {abs(y) for y, x, z in self.band}
        assert all(v >= 0 for v in self.rim.values())
        assert all(v >= 0 for v in self.apex.values())

    def basic(self, w):
        return self.edge.get(w, 0) if w > 0 else -self.edge.get(-w, 0)

    def extra(self, i, t, grouped):
        a = i, t
        table = self.member if grouped else self.single
        return self.low.get(a, 0) + table.get(a, 0)

    def upper(self, j, t, e):
        return self.special.get((j, t, e), self.high.get(e, 0))


class Expenses:
    """Record all occurring corner types and double-four contexts."""

    def __init__(self, s, p):
        self.space = s
        self.p = p
        self.corners = set()
        self.slots = defaultdict(set)
        self.paid = set()
        self.omitted = defaultdict(set)
        self.low_sites = defaultdict(set)
        self.hsites = defaultdict(set)

    def low_row(self, q, rows):
        p = self.p
        fee = 0
        grouped = len(q) > 1
        for a, (i, row) in enumerate(zip(q, rows)):
            d = len(row)
            fee -= (d - 6) * p.unit
            for t, y in enumerate(row):
                u = (t - 1) % d
                x = row[u]
                k = corner(x, y)
                self.corners.add(k)
                fee += p.angle.get(k, 0) + p.apex.get(k, 0)
                if k in p.rim:
                    if (i, min(u, t), max(u, t)) in p.omit:
                        self.omitted[k].add((i, u, t))
                    else:
                        fee += p.rim[k]
                if abs(y) in p.focus:
                    b = band_key(x, y, row[(t + 1) % d])
                    self.slots[y].add(b[1:])
                    fee += p.band.get(b, 0)
        if grouped:
            for (i, t), (j, u) in links(len(q)):
                assert rows[i][t] == -rows[j][u]
            for (i, t), (j, u) in rim(len(q)):
                k = corner(-rows[i][t], -rows[j][u])
                fee -= p.rim.get(k, 0)
                if k in p.rim:
                    self.paid.add((q, i, t, k))
        for j, t in exterior(len(q)) if grouped else single_spokes(len(rows[0])):
            i = q[j]
            w = rows[j][t]
            e = self.space.raw[i][t]
            fee += p.basic(w) + p.extra(i, t, grouped)
            self.low_sites[e].add((i, t, grouped))
        return fee

    def verify_rim(self):
        """A missed receipt is allowed only for incompatible placements."""
        records, raw = self.space.records, self.space.raw
        count = 0
        for q, a, t, k in self.paid:
            src = raw[q[a]][t]
            for i, j, u in self.omitted.get(k, ()):
                x = j if raw[i][j] == -src else u
                assert raw[i][x] == -src
                assert not meets(records, q, a, t, i, x)
                count += 1
        print("Missing rim receipts ruled out", count, flush=True)

    def lows(self, rows):
        worst = -(10**50)
        ties = bad = 0
        for q, W in rows:
            v = self.low_row(q, W)
            if v > worst:
                worst = v
                ex = q, W
            ties += v == 0
            bad += v > 0
        print("Low expenses", len(rows), worst, ties, bad, flush=True)
        if bad:
            print("Example", ex, flush=True)
        assert not bad


def single_spokes(n):
    return ((0, t) for t in range(n))
