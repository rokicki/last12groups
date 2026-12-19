"""Receipts at plain faces, fours, and the two kinds of patch."""

from collections import defaultdict
from itertools import product

from charges import RECTANGLE, direct_key, plain_key, rectangle
from large import outside
from stars import anchor, cap, options, rotate, stars, turn


def plain_faces(price):
    """All three keys must occur in the expense table, in the same frame."""
    known = defaultdict(set)
    for key in price:
        if key[0] == "q":
            _, s, _, a, b, kinds = key
            known[s, a, b].add(kinds[0])
    for s in range(4):
        lists = [[a for a in outside(i) if s not in a] for i in range(1, 4)]
        for rim in product(*lists):
            choices = []
            for i in range(3):
                a, b = rotate(rim, i)[1:]
                label = turn((s,), -i)[0]
                choices.append(known[label, turn(a, -i), turn(b, -i)])
            for kinds in product(*choices):
                if not cap(s, rim, sum(tag > 0 for tag in kinds)):
                    continue
                keys = [plain_key(s, rim, kinds, t) for t in range(3)]
                if all(k in price for k in keys):
                    yield s, rim, kinds, [price[k] for k in keys]


def check_plain(price):
    count, least, centers = 0, None, []
    for s, rim, kinds, fees in plain_faces(price):
        if s == 0 and rim == ((1, 1), (2, 2), (3, 3)):
            if kinds == (RECTANGLE,) * 3:
                centers.append(None)
                continue
            if sorted(kinds) == [-1, RECTANGLE, RECTANGLE]:
                centers.append(fees[kinds.index(-1)])
                continue
        total = sum(fees)
        assert total >= 0, (s, rim, kinds, fees)
        count += 1
        least = total if least is None else min(least, total)
    assert centers.count(None) == 1 and len(centers) == 4
    values = {x for x in centers if x is not None}
    assert len(values) == 1
    print("ordinary plain faces", count, "least", least)
    return values.pop()


def circuits(g):
    candidates, allowed = options(g)
    for a, row in enumerate(allowed[0]):
        for b in row:
            for c in allowed[1][b]:
                for d in allowed[2][c]:
                    if a in allowed[3][d]:
                        yield tuple(v[i] for v, i in zip(candidates, (a, b, c, d)))


def exterior(g, neighbors, i):
    a = neighbors[i][0]
    b = neighbors[(i+1) % 4][0]
    if a or b:
        return [a[0][-2] if a else b[0][1]]
    return [v for v in outside(1) if set(v).isdisjoint(g[0][i])]


def four_receipts(g, price):
    for neighbors in circuits(g):
        sides = [exterior(g, neighbors, t) for t in range(4)]
        for rim in product(*sides):
            fees = []
            for t, payer in enumerate(neighbors):
                left = neighbors[t-1], rim[t-1]
                right = neighbors[(t+1) % 4], rim[t]
                key = direct_key(2+t % 2, anchor(g, t), payer, left, right)
                if key not in price:
                    break
                fees.append(price[key])
            else:
                yield neighbors, rim, fees


def keep_min(table, key, value):
    if key not in table or value < table[key]:
        table[key] = value


def check_fours(price, scale):
    """Also collect the two possible ends of the open four-sector path."""
    count, least = 0, None
    start, finish = {}, {}
    for g in stars(4):
        special = g[0] == ((0, 0), (3, 3), (1, 1), (2, 2))
        for neighbors, rim, fees in four_receipts(g, price):
            total = sum(fees)
            assert total >= 2*scale, (g, neighbors, rim, fees)
            count += 1
            least = total if least is None else min(least, total)
            if not special or rim[2] != (0,):
                continue
            # The E of color 1 sees W2, W3, C2, C3 respectively. Its label
            # on W2,W3 is 0. In the patch the rim runs from W3 to W2.
            (w2, t2), (w3, t3), c2, c3 = neighbors
            state = (turn(rim[0], -1), 1,
                     anchor(w3, 1, -2) if w3 else t3,
                     anchor(w2, -1, -1) if w2 else t2)
            if c2[1] == -1 and rectangle(c3[0], 3):
                assert rim[3] == (0,)
                keep_min(start, state, fees[2] + fees[1])
            if c3[1] == -1 and rectangle(c2[0], 2):
                assert rim[1] == (0,)
                keep_min(finish, state, fees[3] + fees[0])
    print("fours", count, "least", least)
    return start, finish


def check_patches(price, scale, center, start, finish):
    arcs = defaultdict(list)
    for key, fee in price.items():
        if key[0] == "X":
            _, x, y = key
            arcs[x].append((y, fee))

    def extend(costs, n):
        for _ in range(n):
            new = {}
            for x, d in costs.items():
                for y, fee in arcs.get(x, ()):
                    keep_min(new, y, d+fee)
            costs = new
        return costs

    # All closed walks, even if a state or a vertex occurs more than once.
    closed = []
    for a in arcs:
        end = extend({a: 0}, 6)
        if a in end:
            closed.append(end[a])
    assert min(closed) >= 6 * scale
    through = extend(start, 4)
    least = min(through[b] + finish[b] + center for b in through.keys() & finish.keys())
    assert least >= 6 * scale
    print("16 faces", len(closed), "starts, least", min(closed))
    print("15 faces", len(start), "starts,", len(finish), "ends, least", least)


def check_receipts(price, scale):
    center = check_plain(price)
    start, finish = check_fours(price, scale)
    check_patches(price, scale, center, start, finish)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from charges import prices
    check_receipts(*prices())
