"""Untrusted inputs to Crown.Packets. Use python3 -B packets.py 1 or 5."""
import importlib.util
import json
from pathlib import Path
import sys

from shelling import SEARCH, peel, build_from
from moves import MOVES, shift
from disks import original

HERE = Path(__file__).resolve().parent


def ones():
    spec = importlib.util.spec_from_file_location("one", SEARCH / "crown1" / "stars.py")
    star = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(star)
    for j, u, v, four, cols, faces in MOVES:
        a = tuple(map(int, u))
        b = tuple(map(int, v))
        for _, m in star.markings(1, j, a):
            for _, n in star.markings(j, 1, b):
                if four and not m[-1]:
                    continue
                if m[0] or n[0] or m[1] != n[-1] or m[-1] != n[1]:
                    continue
                yield [1, j], [a, b], [m, n], [6] if four else [], list(map(int, cols)), [
                    tuple(int(x, 16) for x in face) for face in faces.split()
                ]


def fives():
    for name in ("disks.txt", "longdisks.txt"):
        for line in (SEARCH / "crown5" / name).read_text().splitlines():
            i, w, m, e, interior, f = json.loads(line)
            w = [tuple(map(int, s)) for s in w]
            m = [tuple(map(int, s)) for s in m]
            old = original(i, w, m, e)[1]
            yield i, w, m, e, list(old[0]) + interior, f


def orient(i, w, m, e, colors, faces, flip):
    """Keep the same two or three centers in a new order, with the induced rim order."""
    r = len(i)
    n = sum(len(t)-r for t in w)
    border = list(range(n))
    j = len(w[0])-r
    if flip:
        if r == 2:
            w = [v[::-1] for v in w]
            m = [u[:1]+u[:0:-1] for u in m]
        else:
            i = [i[0], i[2], i[1]]
            w = [w[t][:1] + w[t][:0:-1] for t in (0,2,1)]
            m = [m[t][1::-1] + m[t][:1:-1] for t in (0,2,1)]
        border = [(j-k)%n for k in range(n)]
        faces = [(a,c,b,s) for a,b,c,s in faces]
    offset = 0
    if e:
        p, = e
        assert r == 2
        u = (border.index(p)-1)%n
        border = border[u:] + border[:u]
        assert border[1] == p
        offset = 1 + u
        if p in (0,j):
            border = [v-(v>p) for v in border if v != p]
    start, steps = peel(faces, border)
    assert len(steps) < 32
    return i,w,m,offset,colors,start,steps


def encode(o, rot):
    i, w, m, offset, colors, (a,b,c,s), steps = o
    pos = i[1] == shift(i[0],1)
    n = shift(i[0],rot) | (pos<<2) | (offset<<15)
    k = 20
    for h,(word,flags) in enumerate(zip(w,m)):
        assert len(word)==len(flags) < 16
        n |= len(word) << (3+4*h)
        for z,f in zip(word,flags):
            n |= (shift(z,rot)+4*f)<<k
            k += 3
    t = colors[b] == shift(colors[a],1)
    n |= (shift(s,rot) + (t<<2) + (shift(colors[a],rot)<<3) + (len(steps)<<5))<<k
    k += 10
    size = 3
    for kind,s,turn in steps:
        rise = kind == 'rise'
        size += 1 if rise else -1
        assert 0 <= turn < size < 32
        n |= ((8*((size-turn)%size)) + 4*rise + shift(s,rot))<<k
        k += 8
    return n


def variants(source):
    for obj in source:
        for flip in (False,True):
            o = orient(*obj, flip)
            for k in range(3):
                yield encode(o,k)


def prepare(job):
    out = HERE / ("disk%d.txt" % job)
    count = 0
    with out.open("w",encoding="ascii") as target:
        for n in variants(ones() if job==1 else fives()):
            print(n,file=target)
            count += 1
    print(out.name,count,out.stat().st_size)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        assert arg in ("1","5")
        prepare(int(arg))
