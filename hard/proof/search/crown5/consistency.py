"""Test compatibility across a low-low edge via each of its two faces."""

from collections import defaultdict

from match import Clash, combined
from stars import paint


def conflict(records, a, b):
    i, t = a
    j, u = b
    try:
        return combined(records[i], t, records[j], u)
    except Clash:
        return True


class Neighbors:
    def __init__(self, records, raw, active):
        self.records = records
        self.raw = raw
        self.bans = set()
        self.index = defaultdict(list)
        for i in active:
            for t, w in enumerate(raw[i]):
                self.index[w].append((i, t))

    def side(self, a, s):
        # s = 0 for the smaller list on this edge after rotating colors
        i, t = a
        p, _m = self.records[i][0]
        left = paint(p[t - 1], t % 2) < paint(p[t], t % 2)
        sign = -1 if left != s else 1
        u = (t + sign) % len(p)
        small = paint(p[u - 1], u % 2) < paint(p[u], u % 2)
        return (i, u), int(small != (sign == 1))

    def key(self, a):
        i, t = a
        return self.raw[i][t]

    def possible(self, a, b):
        return self.key(a) == -self.key(b) and (a, b) not in self.bans

    def third(self, a, b, s):
        u, x = self.side(a, s)
        v, y = self.side(b, s)
        if not self.records[u[0]][1][u[1]] or not self.records[v[0]][1][v[1]]:
            return True
        # At a genuine third corner the two opposite spokes meet on
        # the same face as the selected side at both ends.
        for w in self.index[-self.key(u)]:
            if self.possible(u, w):
                z, j = self.side(w, x)
                if j == y and self.possible(z, v):
                    return True
        return False

    def ban(self, a, b):
        self.bans.update(((a, b), (b, a)))

    def verify(self, trials):
        more = []
        for a, b in trials:
            assert self.key(a) == -self.key(b)
            if conflict(self.records, a, b):
                self.ban(a, b)
            else:
                more.append((a, b))
        print("Direct", len(self.bans) // 2, "remaining", len(more), flush=True)
        while more:
            old = len(more)
            trial, more = more, []
            for a, b in trial:
                if all(self.third(a, b, s) for s in (0, 1)):
                    more.append((a, b))
                else:
                    self.ban(a, b)
            print("Third corner", old - len(more), "remaining", len(more), flush=True)
            if old == len(more):
                break
        return more
