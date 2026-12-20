"""Serialize suggested indices for the Lean class 5 checker.

Lists are opaque data. Correctness does not require trusting the index
assignments or the Python enumeration used to generate them.
"""
from orbs import ROOT, SOURCE
from stars import stars, splits


def tone(t):
    if not t:
        return 0
    return t[0]+1 if len(t)==1 else 6+5*t[0]+t[1]


def star(g):
    return sum((tone(t)+32*m) << (6*i) for i,(t,m) in enumerate(zip(*g))) if g else 0


def lines(name, values):
    path = ROOT / "cert" / (name+"5.txt")
    with path.open("w", encoding="ascii") as f:
        for n in values:
            print(n,file=f)
    print(path.name,path.stat().st_size,flush=True)


def base():
    for n in (4,6,8,10):
        for w in stars(n):
            if n<8 or splits(w) is not None:
                yield star(w)


def pack(data):
    v = 0
    for a, width in reversed(data):
        assert 0 <= a < 1 << width
        v = (v << width) + a
    return v


def small(space):
    from local5 import low
    table = {(): 0}

    def slot(g):
        return table.setdefault(g, len(table)), 12

    def row(g, h, rim):
        items = [slot(g)]
        for u, t in zip(h, rim):
            items += [slot(u), (tone(t or (0,)), 5)]
        return pack(items)

    def key(k):
        return pack([slot(g) for g in k[:4]] + [(tone(x), 5) for x in k[4:]])

    lines("low", (row(*r) for r in low(space.pairs,space.triples)))
    lines("keys",(key(k) for k in space.keys[1:]))
    lines("slots",map(star,table))


def hints():
    from prices import Prices
    p = Prices(SOURCE / "crown5/prices.txt")
    lines("skip", sorted(p.skips))
    lines("ban", (pack([(i,17), (t,3), (j,17), (u,3)])
                   for (i,t),(j,u) in p.bans))


if __name__ == "__main__":
    from disks import replacements
    from space import Space
    hints()
    lines("base",base())
    small(Space(*replacements(SOURCE / "crown5/disks.txt")))
