"""Small exhaustive checks on the conventions for stars and spokes."""

from itertools import product

from affine5 import ROWS
from groups import RECT, E
from local5 import edge, facing, reflect, tagged
from stars import mark, move, orbit, rotate, turn, weight, words


def check_words():
    # Work with uncentered entries and all reduced linear words.
    for i in (1, 2, 3):
        for a in range(4):
            assert weight(i, a) == ROWS[a][i - 1] - 1
            assert weight(i, a ^ i) == -weight(i, a)

    def generate(w, d, b):
        if len(w) == d:
            if b == 0 and w[-1] != w[0]:
                yield w
        else:
            for a, r in enumerate(ROWS):
                if not w or a != w[-1]:
                    yield from generate(w + (a,), d, b + (-1) ** len(w) * r[0])

    for n in (4, 6, 8, 10):
        all_words = set(generate((), n, 0))
        expanded = {
            rotate(v, t) for w in words(n) for v in (w, w[::-1]) for t in range(0, n, 2)
        }
        assert all_words == expanded
        if n == 4:
            for i in (1, 2, 3):
                for j in (turn(i), turn(i, -1)):
                    for w in all_words:
                        check_four(i, j, tuple(turn(a, i - 1) for a in w))
    for g in (RECT, E):
        assert min(orbit(g)) == g and list(orbit(g)).count(g) == 1


def check_four(i, j, w):
    assert set(w) == set(range(4))
    p, _ = mark(w, i, j, (0,) * 4)
    k = w[0] ^ w[-1] ^ j
    assert k in (0, i)
    for t, a in enumerate(w):
        y = j ^ ((t % 2) * i)
        b = w[t - 1]
        assert b ^ a == y ^ k and a ^ w[t - 2] == i
        assert p[t] == tuple(sorted((a, a ^ k)))
        assert (b ^ k, a ^ k) == (a ^ y, b ^ y)
        assert weight(y, a) - weight(y, b) == weight(y, a ^ k) - weight(y, b ^ k)
        if a ^ b in (i, i ^ y):
            # If y were also a four, its D flip causes a cancellation.
            assert a ^ b == i ^ y
            assert b ^ y == w[t - 2] or a ^ y == w[(t + 1) % 4]


def check_spokes(keys):
    # Start at the tail, in the canonical sense. At the head the flanks
    # are interchanged. Their anchors shift by +1 on the right flank and
    # -1 on the left flank. The head becomes color 1.
    def repaint(p):
        return tuple(sorted(turn(a, -1) for a in p))

    for key in keys:
        a, b, l, r, p, q, e, f = key
        assert p < q
        for v in (key, reflect(key)):
            assert reflect(reflect(v)) == v
            assert edge(0, *v)[0] == key
        other = (
            move(b, 0, -1),
            move(a, 0, -1),
            move(r, 1, -1),
            move(l, -1, -1),
            repaint(q),
            repaint(p),
            repaint(f),
            repaint(e),
        )
        reflected = reflect(other)
        assert edge(1, *other) == (key, 1)
        assert edge(1, *reflected) == (key, 0)
        if not a:
            assert facing(key, 0) == key[2:3] + (b,) + key[3:]
        if not b:
            assert facing(key, 1) == other[2:3] + (other[1],) + other[3:]
    for a, b, l, r in product((0, 1), repeat=4):
        m = a + 2 * b + 4 * l + 8 * r
        assert tagged(m, 0, 0) == m
        assert tagged(a + 2 * b + 4 * r + 8 * l, 0, 1) == m
        assert tagged(b + 2 * a + 4 * r + 8 * l, 1, 1) == m
        assert tagged(b + 2 * a + 4 * l + 8 * r, 1, 0) == m
