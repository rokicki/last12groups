"""Build the weighted walks used at degrees eight and up."""

from collections import Counter, defaultdict

from prices import band_key, corner


class Walks:
    def __init__(self, expenses):
        self.x = expenses
        self.p = p = expenses.p
        # If a triple violates balance, at least one corner is negative.
        # Collect the possible neighbors of every such corner.
        self.watch = set()
        for k, v in p.angle.items():
            if v < 0:
                self.watch.update(k)
        charge = defaultdict(dict)
        for a, b in set(p.angle) | set(p.rim):
            v = p.angle.get((a, b), 0) + p.rim.get((a, b), 0)
            if v:
                charge[-a][b] = charge[b][-a] = v
        self.charge = charge

    def weighted(self, layers, j):
        """Add memory at states where the cost depends on the previous edge.

        The input has one layer per gap (a single layer for a long walk).
        The output charges spoke, corner and, if applicable, the previous
        double-four edge. An output state is (old state, r, x), with x the
        preceding spoke when needed and r its predecessor at a band.
        """
        p = self.p
        n = len(layers)
        ids = [{} for k in layers]

        def number(t, a):
            return ids[t].setdefault(a, t + n * len(ids[t]))

        arcs = []
        for t, L in enumerate(layers):
            u = (t + 1) % n
            arcs.append([(number(t, a), number(u, b), w) for a, b, w in L])
        m = 1 + max((v for D in ids for v in D.values()), default=-1)
        before = [set() for i in range(m)]
        after = [set() for i in range(m)]
        for L in arcs:
            for a, b, w in L:
                before[b].add(w)
                after[a].add(w)
        remember = [set() for i in range(m)]
        for i, (U, V) in enumerate(zip(before, after)):
            if not U or not V:
                continue
            selected = any(abs(w) in p.focus for w in V)
            marked = [w for w in V if abs(w) in self.watch]
            for x in U:
                for y in V if abs(x) in self.watch else marked:
                    self.x.corners.add(corner(x, y))
                if selected or (x in self.charge and not V.isdisjoint(self.charge[x])):
                    remember[i].add(x)

        labels = []
        states = [{} for i in range(m)]

        def state(b, r, x, old):
            if (r, x) not in states[b]:
                states[b][r, x] = len(labels)
                labels.append(old)
            return states[b][r, x]

        for t, L in enumerate(arcs):
            for (a, b, w), (_, old, _) in zip(L, layers[t]):
                if abs(w) in p.focus:
                    for x in before[a]:
                        assert abs(x) not in p.focus and x in remember[a]
                        state(b, x, w, old)
                else:
                    state(b, 0, w if w in remember[b] else 0, old)
        result = []
        for t, L in enumerate(arcs):
            out = []
            for a, b, w in L:
                e = abs(w) // 16
                extra = p.upper(j, t, e)
                if self.x.space.keys[e][int(w > 0)]:
                    self.x.hsites[e if w > 0 else -e].add((j, t))
                else:
                    assert extra == 0
                cost = p.basic(w) + extra
                selected = abs(w) in p.focus
                v = w if w in remember[b] else 0
                for (r, x), i in states[a].items():
                    z = cost
                    if x in self.charge:
                        z += self.charge[x].get(w, 0)
                    if r:
                        k = band_key(r, x, w)
                        self.x.slots[x].add(k[1:])
                        z += p.band.get(k, 0)
                    if selected:
                        assert x and not r
                        target = states[b][x, w]
                    else:
                        target = states[b][0, v]
                    out.append((i, target, z))
            result.append(out)
        return labels, result

    def medium(self, table):
        t = Counter()
        worst = {}
        for j, (g, L) in enumerate(table):
            if not L[0]:
                continue
            _, W = self.weighted(L, j)
            d = len(L)
            value = max_cycle(W) - (d - 6) * self.p.unit
            worst[d] = max(worst.get(d, value), value)
            t[d, value == 0] += 1
            assert value <= 0, (j, g, value)
        print("Degrees eight and ten", dict(t), worst, flush=True)

    def large(self, states, arcs):
        old, (out,) = self.weighted([arcs], -1)
        print("Long graph", len(states), len(arcs), len(old), len(out), flush=True)
        return [states[a] for a in old], out


def max_cycle(W):
    """Greatest weight of a closed walk using each layer once, in order."""
    m = min(range(len(W)), key=lambda t: len({i for i, j, c in W[t]}))
    ordered = W[m:] + W[:m]
    best = None
    for a in {i for i, j, c in W[m]}:
        prev = {a: 0}
        for layer in ordered:
            nxt = {}
            for i, j, c in layer:
                v = prev.get(i)
                if v is not None:
                    val = v + c
                    if j not in nxt or val > nxt[j]:
                        nxt[j] = val
            prev = nxt
        if a in prev and (best is None or prev[a] > best):
            best = prev[a]
    assert best is not None
    return best
