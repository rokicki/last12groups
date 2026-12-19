"""Rectangular sixes at a face labeled 0, with their intervening fours."""

from collections import defaultdict
from itertools import product

from match import Clash, View, neighborhood, tree
from stars import move

RECT = (((0,), (2, 2), (3, 3)) * 2, (0, 0, 1) * 2)
E = (((0, 0), (3, 3), (1, 1), (2, 2)), (0,) * 4)


def selected(g, h):
    if g != RECT:
        return None
    left = h[0] == move(RECT, 1, 1)
    right = h[1] == move(RECT, 0, 2)
    if left and right:
        return 3
    if left and not h[1]:
        return 0
    if right and not h[0]:
        return 1
    return None


def groups(records, raw):
    choices = defaultdict(list)
    fours = defaultdict(list)
    for i, (g, h) in enumerate(records):
        if g == E:
            fours[-raw[i][2], -raw[i][3]].append(i)
        choices[selected(g, h)].append(i)
    for a in choices[None]:
        yield (a,)
    for kind in ((0, 1), (3, 3, 3)):
        for centers in product(*(choices[k] for k in kind)):
            if len(centers) == 3 and min(centers) != centers[0]:
                continue
            options = []
            for t, a in enumerate(centers):
                if t == 1 and len(centers) == 2:
                    break
                b = centers[(t + 1) % len(centers)]
                if raw[a][0] != -raw[b][1]:
                    options.append([])
                    break
                options.append(fours[raw[a][5], raw[b][2]])
            for extra in product(*options):
                yield centers + extra


def links(size):
    """Pairs of internal half-edges."""
    m = 2 if size == 3 else 3
    assert size in (3, 6)
    for j in range(size - m):
        k = (j + 1) % m
        yield (j, 0), (k, 1)
        yield (j, 5), (m + j, 2)
        yield (k, 2), (m + j, 3)


def rim(size):
    """Pairs of edges meeting at a rim position, in each full wedge."""
    m = 2 if size == 3 else 3
    assert size in (3, 6)
    for j in range(size - m):
        yield (j, 4), (m + j, 1)
        yield ((j + 1) % m, 3), (m + j, 0)


def overlay(records, q):
    """Place all views at the indicated central face and its neighbors."""
    m = 2 if len(q) == 3 else 3
    v = View()
    bases = []
    for j, i in enumerate(q):
        graph, faces = neighborhood(*records[i])
        off = v.append(graph, j if j < m else j - m + 2)
        bases.append(tuple(off + x for x in faces))
        if j < m:
            v.join(bases[0][0], bases[j][0])
        else:
            v.join(bases[j - m][5], bases[j][2])
    return v, bases


def forbidden(records, q):
    try:
        if len(q) == 1:
            graph, _f = neighborhood(*records[q[0]])
            return tree(graph)
        view, bases = overlay(records, q)
    except Clash:
        return True
    p, l, index = view.graph()
    return tree((p, l), index[bases[0][0]])


def meets(records, q, a, t, i, j):
    """Can the vertex at (i,j) be across spoke t of group member a?"""
    m = 2 if len(q) == 3 else 3
    try:
        view, bases = overlay(records, q)
        r = (a if a < m else a - m + 2) + 1 + t % 2
        graph, f = neighborhood(*records[i])
        offset = view.append(graph, r)
        x = bases[a][t]
        y = offset + f[j]
        if view.labels[x] != view.labels[y]:
            y = offset + f[j - 1]
        view.join(x, y)
    except Clash:
        return False
    p, l, index = view.graph()
    return not tree((p, l), index[bases[0][0]])
