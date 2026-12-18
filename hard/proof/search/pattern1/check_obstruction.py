#!/usr/bin/env python3
"""Exact obstruction for charges transferred between fully decorated face sides."""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


def require(flag, *args):
    if not flag:
        raise ValueError(args)


# Positive edge positions 1..5 in b b b t B B t t, negative for the inverse.
turns = (0, 0, 1, 0, 2)
signs = (1, 1, 1, -1, -1)
cuts = {
    (13, 14, 15, 16): ((1, 2), (3,), (4,), (5,)),
    (17, 18, 19): ((1,), (2, 3), (4, 5)),
    (20, 21, 22): ((1, 2), (3,), (4, 5))
}
nxt, arc, face = {}, {}, {}
for f, rows in cuts.items():
    require(sum(rows, ()) == (1, 2, 3, 4, 5))
    for i, j, run in zip(f, f[1:]+f[:1], rows):
        nxt[i], nxt[~j] = j, ~i
        face[i] = face[~i] = f
        arc[i] = run
        # The inverse arc ends at the mirror of the previous corner.
        arc[~f[f.index(i)-1]] = tuple(-v for v in reversed(run))
prv = {j: i for i, j in nxt.items()}


def turn(i):
    return turns[i-1] if i > 0 else -turns[(-i-2) % 5]


def sign(i):
    return signs[abs(i)-1] * (1 if i > 0 else -1)


def match(i, j):
    u, v = arc[i], arc[j]
    if len(u) != len(v):
        return False
    for a, b in zip(u, reversed(v)):
        if a == -b or sign(a) != -sign(b):
            return False
    return all((turn(a) + turn(b)) % 6 == 0
               for a, b in zip(u[:-1], reversed(v[:-1])))


# At (i,P) the list P, in positive face order, gives the predecessor
# corners at the positive ends of every incident edge.
def left(c):
    i, P = c
    f = face[i]
    if i >= 0:
        return P[f.index(i)]
    return ~nxt[P[f.index(nxt[~i])]]


def forward(c):
    return nxt[c[0]], c[1]


def opposite(edge):
    (i, P), (j, Q) = edge
    return ((prv[j], Q), (nxt[i], P))


def mirror(edge):
    (i, P), (j, Q) = edge
    return ((~j, Q), (~i, P))


def canonical(edge):
    return min(edge, mirror(edge))


def main():
    directed, visits = Counter(), defaultdict(Counter)
    vertices = lines = 0
    value = Fraction(0)
    text = Path(__file__).with_name("obstruct1.txt").read_text()
    for line in text.splitlines():
        number, *data = line.split()
        n = int(number)
        corners = []
        for token in data:
            i, *L = map(int, token.split(','))
            require(len(L) == len(face[i]), token)
            for k, l in zip(face[i], L):
                require(match(k, nxt[l]), k, l)
            P = tuple(L)
            corners.append((i, P))
            visits[face[i], P][i if i >= 0 else ~i] += n
        require(n > 0 and len(corners) >= 3)
        require(sum(turn(arc[i][-1]) for i, _ in corners) % 6 == 0, line)
        vertices += n
        lines += 1
        for c, d in zip(corners, corners[1:]+corners[:1]):
            require(left(d) == c[0] and nxt[left(forward(c))] == d[0], c, d)
            require(match(nxt[c[0]], d[0]), c, d)
            directed[canonical((c, d))] += n
            k = len(c[1])
            value += n*Fraction(k-2, k)
    for e, n in directed.items():
        require(directed[canonical(opposite(e))] == n, e)
    for (f, P), counts in visits.items():
        require(len(counts) == len(f) and len(set(counts.values())) == 1, f, P)
    require(value == sum((len(f)-2)*visits[f, P][f[0]] for f, P in visits))
    require(value < 2 * vertices)
    print('PASS', lines, 'types,', vertices, 'vertices,', len(visits), 'face patterns')
    print('Budget', value, 'short by', 2*vertices-value, 'average', value/vertices)


if __name__ == '__main__':
    main()
