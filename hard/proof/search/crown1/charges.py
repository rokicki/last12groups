"""Encode observations for the class 1 integer charge table."""

import ast
from collections import Counter
from pathlib import Path

from stars import anchor, cache, reflect, rotate, shift, turn


def prices():
    table = {}
    with Path(__file__).with_name("prices.txt").open(encoding="ascii") as f:
        scale = int(next(f))
        assert scale > 0 and scale % 5 == 0
        for line in f:
            number, text = line.split()
            key = ast.literal_eval(text)
            value = int(number)
            assert key not in table
            # Bounds used for the two ends of a protected edge.
            bound = {"q": 8, "H": 4, "S": 4, "X": 5, "N": 2}[key[0]]
            assert 4 * value >= -bound * scale
            if key[0] == "N":
                assert 2 * value <= scale
            table[key] = value
    print("scale", scale, "entries", sorted(Counter(k[0] for k in table).items()))
    return table, scale


@cache
def encode(p):
    number = 1
    for a in p:
        digit = a[0]+1 if len(a) == 1 else 6+5*a[0]+a[1]
        assert 1 <= digit < 32
        number = 32 * number + digit
    return number


@cache
def signature(neighbor):
    g, tag = neighbor
    if not g:
        return tag
    p, m = g
    assert len(p) == 6
    return encode(p) + 32**7 * sum(bit << i for i, bit in enumerate(m))


@cache
def corner(g, tag, t, color, reverse):
    if not g:
        return tag
    p, _ = anchor(g, t, 1-color)
    assert len(p) == 6
    return encode(p[4:1:-1] if reverse else p[2:5])


def frame(s, rim, types):
    # Data at the corner of color 1. A neighboring six can report the
    # missing list across the opposite side.
    far = rim[0] if types[1] > 0 or types[2] > 0 else ()
    return ("q", s, far, rim[1], rim[2], types)


def plain_key(s, rim, types, t):
    a = tuple(turn(x, -t) for x in rotate(rim, t))
    return frame(shift(s, -t), a, rotate(types, t))


@cache
def single(parity, before, label, after, left, right, self_type):
    a = corner(*left, -1, 2+parity, parity)
    b = corner(*right, 0, 3-parity, parity)
    near = (before, after) if parity else (after, before)
    types = (self_type, b, a) if parity else (self_type, a, b)
    h, k = left[0], right[0]
    far = h[0][-2] if h else k[0][1] if k else ()
    return frame(label, (far, *near), types)


def reverse_flank(data):
    (g, tag), outer = data
    return (reflect(g), tag), outer


@cache
def direct_key(j, four, payer, left, right):
    """View from the four, now color 1, gap 0 pointing to payer of color j."""
    g, tag = payer

    def describe(flank):
        neighbor, outer = flank
        number = signature(neighbor)
        return number if g else (number, outer)

    base = g or four
    forward = (base, describe(left), describe(right))
    backward = (reflect(base), describe(reverse_flank(right)), describe(reverse_flank(left)))
    return ("S" if g else "H", j, tag, *min(forward, backward))


@cache
def double(parity, before, after, left, right, four, self_at_four):
    """Turn the observation around to face the paying vertex of color 1."""
    step = 1-(3-parity)

    def flank(v, r, a):
        return ((anchor(v[0], r, step), v[1]), turn(a, step))

    return direct_key(shift(1, step), anchor(four, 0, step), self_at_four,
                      flank(right, 1, after), flank(left, -1, before))


RECTANGLE = encode(((3, 3), (0,), (2, 2)))


@cache
def rectangle(h, color):
    """The six with cyclic pattern 0,22,33,0,22,33 in its own colors."""
    if not h or len(h[0]) != 6:
        return False
    p, m = anchor(h, 0, 1-color)
    return (sum(m) == 2 and p[:3] == p[3:]
            and set(p[:3]) == {(0,), (2, 2), (3, 3)})


def rim_type(neighbor, color, reverse):
    h, tag = neighbor
    if not h:
        return tag
    v = anchor(h, 0, 1-color)
    return reflect(v) if reverse else v


@cache
def triple(parity, before, after, first_marked, left, right, start, end):
    """Pay for a 0,1,0 rim sector. Direct it from color 2 towards color 3."""
    if parity:
        before, after = after, before
        left, right = right, left
        start, end = end, start
        first_marked = 1-first_marked
    source = (before, first_marked, rim_type(left, 2, parity), rim_type(start, 1, parity))
    target = (turn(after, 1), 1-first_marked, rim_type(end, 1, parity),
              rim_type(right, 3, parity))
    return ("X", source, target)
