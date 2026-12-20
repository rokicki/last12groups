"""Generate a sequence of single triangle attachments for a triangulated disk.

Peel from the outside. Removing a triangle across (a,b) replaces a,b on the
rim by a,c,b when c is interior, or deletes the common vertex when the
triangle occupies two consecutive boundary edges. The script read backwards
uses only the first three colors and rotations, rise and fall.
"""
from collections import Counter
import json
from pathlib import Path
import sys

SEARCH = Path(__file__).resolve().parents[2] / "hard" / "proof" / "search"
sys.path.insert(0, str(SEARCH / "crown1"))
sys.path.insert(0, str(SEARCH / "crown5"))
from moves import MOVES


def peel(triangles, rim):
    links = {}
    for a, b, c, s in triangles:
        for _ in range(3):
            assert (a, b) not in links
            links[a, b] = c, s
            a, b, c = b, c, a
    rim = list(rim)
    word = []
    while len(links) > 3:
        for i, a in enumerate(rim):
            b = rim[(i + 1) % len(rim)]
            c, s = links[a, b]
            if c not in rim:
                value = "fall"
                nxt = [a, c] + rim[i+1:] + rim[:i]
            elif rim[(i + 2) % len(rim)] == c:
                value = "rise"
                nxt = [a] + (rim[i+1:]+rim[:i])[1:]
            else:
                continue
            assert len(set(nxt)) == len(nxt)
            word.append((value, s, i))
            del links[a, b], links[b, c], links[c, a]
            rim = nxt
            break
        else:
            raise AssertionError((rim, links))
    a, b, c = rim
    x, s = links[a, b]
    assert c == x
    return (a, b, c, s), word[::-1]


def build_from(word, colors, d):
    (a, b, c, s), additions = word
    def other(a, b):
        assert a != b and 0 < a < 4 and 0 < b < 4
        return a ^ b
    def value(i, s):
        idx = (s - i) % 3 + 1 if s else 0
        return ((0,1,-2,3) if d == 1 else (0,2,-1,3))[idx]
    def triangle(a, b, c, s):
        assert c == other(a,b)
        sign = 1 if b == a % 3+1 else -1
        return [(i, sign * value(i,s), 1) for i in (a,b,c)]
    path = triangle(colors[a], colors[b], colors[c], s)
    degrees, zeros = [], int(s == 0)
    def join(x,y):
        assert x[0] == y[0]
        return x[0], x[1]+y[1], x[2]+y[2]
    for kind, s, i in additions:
        zeros += int(s == 0)
        if kind == 'rise':
            a, c = path[:2]
            x, y, z = triangle(a[0],other(a[0],c[0]),c[0],s)
            path[:2] = [join(a,x),y,join(c,z)]
        else:
            a, c, b = path[:3]
            x, y, z = triangle(a[0],b[0],c[0],s)
            center = join(c,z)
            assert center[1] == 0
            degrees.append(center[2])
            path[:3] = [join(a,x),join(b,y)]
        assert 0 <= i < len(path)
        path = path[-i:] + path[:-i]
    return path, degrees, zeros


def disks():
    for *_, col, faces in MOVES:
        yield 1, list(map(int,col)), [tuple(int(x,16) for x in t) for t in faces.split()], len(col)-2
    for name in ("disks.txt","longdisks.txt"):
        with (SEARCH / "crown5" / name).open() as f:
            for line in f:
                centers, words, flags, extra, inner, faces = json.loads(line)
                from disks import original
                _,old,_ = original(centers, [list(map(int,w)) for w in words],
                                   [list(map(int,m)) for m in flags], extra)
                n = len(old[0])
                assert len(faces) == n + 2*len(inner) - 2
                colors = list(old[0]) + inner
                yield 5, colors, faces, n


def verify(d, colors, faces, n):
    word = peel(faces, range(n))
    desc, degrees, zeros = build_from(word, colors, d)
    assert zeros == sum(s==0 for *_,s in faces)
    assert [(x, size) for x, _, size in desc] == [(colors[k],sum(k in cell[:3] for cell in faces)) for k in range(n)]
    assert sorted(degrees) == sorted(sum(k in cell[:3] for cell in faces) for k in range(n,len(colors)))
    turns = [0]*n
    for a, b, c, _ in faces:
        sign = 1 if colors[b] == colors[a] % 3 + 1 else -1
        for i in (a,b,c):
            if i < n:
                turns[i] += sign
    if d == 5:
        from disks import signature
        cs, loads, _, _, _, _ = signature(dict(enumerate(colors)), faces, list(range(n)))
        assert [(x, u-t) for (x,u,_),t in zip(desc,turns)] == list(zip(cs, loads))
    else:
        from moves import disk
        target, _ = disk(colors, list(range(n)), faces)
        assert [(x, 2*u-t) for (x,u,_),t in zip(desc,turns)] == target
    return word


if __name__ == "__main__":
    count = Counter()
    for d, colors, faces, n in disks():
        _, word = verify(d, colors, faces, n)
        count[d] += 1
        count["triangles"] += len(word)+1
        count.update(kind for kind,_,_ in word)
        count["max"] = max(count["max"], len(word)+1)
    print(count)
