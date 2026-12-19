"""Check all ordinary vertices of degrees six, eight and ten."""

from itertools import combinations

from stars import anchor, options, role, stars
from charges import RECTANGLE, corner, double, rectangle, single, triple


def can_start_sector(g, t):
    """Is there room for a three-face sector starting at gap t?"""
    p, m = anchor(g, t)
    return (not m[0] and not m[3] and m[1] + m[2] == 1 and
            all(set(a) == {b} for a, b in zip(p, (0, 1, 0))))


def partitions(g):
    """All ways to replace disjoint pairs of blocks by rim sectors."""
    p, m = g
    n = len(p)
    starts = [t for t in range(n) if can_start_sector(g, t)]
    for size in range(len(starts)+1):
        for used in combinations(starts, size):
            if any((i-j) % n < 3 for i in used for j in used if i != j):
                continue
            covered = {(i+r) % n for i in used for r in (1, 2)}
            yield [(t, 3 if t in used else 1 + m[(t+1) % n])
                   for t in range(n) if not m[t] and t not in covered]


def matrix(g, t, length, candidates, allowed, price):
    """Return lists of (next index, expense) for each initial index."""
    p, m = g
    n = len(p)
    six = n == 6
    own = role(g)
    end = (t+length) % n
    before, after = p[t-1], p[end]
    start_type = (anchor(g, t) if six else (), own)
    end_type = (anchor(g, end) if six else (), own)
    if length == 1:
        tag = corner(g, 1, t, 1, t % 2) if six else own
        if tag == RECTANGLE and p[t] == (0,) and before == ((3-t % 2),)*2 and after == ((2+t % 2),)*2:
            assert rectangle(g, 1)
    if length == 2:
        gap = (t+1) % n
        assert len(candidates[gap]) == 1
        four = candidates[gap][0][0]
        payer = (anchor(g, gap, 1-(3-t % 2)) if six else (), own)

    result = []
    for a, left in enumerate(candidates[t]):
        # Keep only paths for which the prescribed inner six is possible.
        possible = {a}
        for step in range(length):
            i = (t+step) % n
            j = (i+1) % n
            possible = {q for r in possible for q in allowed[i][r]}
            if length == 3 and step < 2 and not m[j]:
                possible = {q for q in possible if rectangle(candidates[j][q][0], 2 + j % 2)}
        row = []
        for b in possible:
            right = candidates[end][b]
            if length == 1:
                key = single(t % 2, before, p[t][0], after, left, right, tag)
            elif length == 2:
                key = double(t % 2, before, after, left, right, four, payer)
            else:
                key = triple(t % 2, before, after, m[(t+1) % n],
                             left, right, start_type, end_type)
            row.append((b, price[key]))
        result.append(row)
    return result


def circular(matrices):
    """Maximum weight of a circuit using the matrices once in cyclic order."""
    idx = min(range(len(matrices)), key=lambda i: len(matrices[i]))
    order = matrices[idx:] + matrices[:idx]
    for a in range(len(order[0])):
        totals = {a: 0}
        for matrix in order:
            nxt = {}
            for b, cost in totals.items():
                for c, value in matrix[b]:
                    trial = cost + value
                    if c not in nxt or nxt[c] < trial:
                        nxt[c] = trial
            totals = nxt
            if not totals:
                break
        if a in totals:
            yield totals[a]


def check_small(price, scale):
    for n in (6, 8, 10):
        count = cases = 0
        largest = None
        for g in stars(n):
            count += 1
            candidates, allowed = options(g)
            cache = {}
            for parts in partitions(g):
                cases += 1
                for t, length in parts:
                    if (t, length) not in cache:
                        cache[t, length] = matrix(g, t, length, candidates, allowed, price)
                for cost in circular([cache[part] for part in parts]):
                    assert cost <= (n-6) * scale, (n, g, parts, cost)
                    largest = cost if largest is None else max(largest, cost)
        print("degree", n, "stars", count, "partitions", cases, "maximum", largest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from charges import prices
    from moves import check_moves
    from stars import FORBIDDEN
    FORBIDDEN.extend(check_moves())
    check_small(*prices())
