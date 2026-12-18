"""Prove four trace identities in every characteristic. Python 3, no packages.

Input for class 5 is the index-12 cover, with X_0 collapsed. The other
test starts from the three-generator cyclic presentation in class1.md.
Run with assertions enabled. No saved polynomial tables are needed.
"""
from collections import defaultdict
from functools import lru_cache


def inverse(w):
    return tuple(-i for i in reversed(w))


def cancel(w):
    stack = []
    for i in w:
        if stack and stack[-1] == -i:
            stack.pop()
        else:
            stack.append(i)
    return tuple(stack)


def cover5():
    # Signed edges use (i + 1) for the positive edge X_i.
    rows = [(1+i, 1+(i+3)%12, 1+(i+6)%12, -1-(i+10)%12)
            for i in range(12)]
    images = {0: (), 3: (1,), 8: (2,), 11: (3,)}
    def subst(w):
        return cancel(sum((images[i-1] if i > 0 else inverse(images[-i-1])
                           for i in w), ()))
    for h in (5, 2, 11, 9, 8, 0, 4, 1):
        r = rows[h]
        j, = [j for j, i in enumerate(r) if abs(i)-1 not in images]
        w = r[j+1:] + r[:j]
        images[abs(r[j])-1] = subst(inverse(w) if r[j] > 0 else w)
        assert not subst(r)
    assert len(images) == 12
    return [subst(rows[h]) for h in (3, 6, 7, 10)]


def cyclic1():
    return [(i, i, i, -j, -k, j, -k)
            for i, j, k in ((1,2,3), (2,3,1), (3,1,2))]


def signs(words):
    # A sign change of the lift of generator i toggles these relations.
    shifts = {0}
    for i in (1, 2, 3):
        s = sum(1 << j for j, w in enumerate(words) if w.count(i)%2 != w.count(-i)%2)
        shifts |= {s ^ t for t in shifts}
    return [v for v in range(1 << len(words)) if v == min(v ^ t for t in shifts)]


# A monomial is a sorted tuple of variable numbers including repetitions.
# The trace variables are X,Y,Z,XY,YZ,XZ,XYZ in this order.
def sub(p, q, factor=1):
    r = p.copy()
    for m, c in q.items():
        r[m] = r.get(m, 0) - factor*c
        if not r[m]:
            del r[m]
    return r


def mul(p, q):
    r = defaultdict(int)
    for u, a in p.items():
        for v, b in q.items():
            r[tuple(sorted(u+v))] += a*b
    return {m: a for m, a in r.items() if a}


@lru_cache(None)
def trace(w):
    if not w:
        return {(): 2}
    u = cancel(w)
    if u != w:
        return trace(u)
    # Move inverse letters first. Otherwise choose a cyclic representative.
    u = min(w[i:]+w[:i] for i in range(len(w)))
    if w != u:
        return trace(u)
    if w[0] < 0:
        i = -w[0]
        return sub(mul({(i,): 1}, trace(w[1:])), trace((i,)+w[1:]))
    if len(w) == 1:
        return {w: 1}
    for j, t in enumerate(w):
        for k in range(j+1, len(w)):
            if w[k] == t:
                # tr(T U T V) = tr(T U) tr(T V) - tr(U^-1 V).
                u, v = w[j+1:k], w[k+1:]+w[:j]
                return sub(mul(trace((t,)+u), trace((t,)+v)), trace(inverse(u)+v))
    if w == (1,3,2):
        return {(1,5): 1, (2,6): 1, (3,4): 1, (1,2,3): -1, (7,): -1}
    i = {(1,2): 4, (2,3): 5, (1,3): 6, (1,2,3): 7}[w]
    return {(i,): 1}


def equations(words, mask):
    result = []
    for j, w in enumerate(words):
        sign = -1 if (mask >> j) & 1 else 1
        for i in range(len(w)):
            r = w[i:] + w[:i]
            for k in sorted({len(w)//2, (len(w)+1)//2}):
                for u in ((), (1,), (2,), (3,)):
                    p = sub(trace(r[:k]+u), trace(inverse(r[k:])+u), sign)
                    if p and p not in result:
                        result.append(p)
    return result


def key(m):
    return len(m), m[::-1]


def complexity(p):
    return sum(c.bit_length() for c in p.values())


def reduce_by(p, basis):
    for m, b in basis.items():  # Insertion order, largest leading monomial first
        if m in p:
            n = (p[m] + b[m]//2)//b[m]
            p = sub(p, b, n)
    return p


def triangular(rows):
    # Every new polynomial is an integral combination of the input rows.
    groups = defaultdict(list)
    def insert(p):
        if p:
            groups[max(p, key=key)].append(p)
    for p in rows:
        insert(p)
    basis = {}
    while groups:
        m = max(groups, key=key)
        batch = groups.pop(m)
        b = min(batch, key=lambda p: (abs(p[m]), complexity(p)))
        if b[m] < 0:
            b = {u: -c for u, c in b.items()}
        for p in batch:
            insert(sub(p, b, (p[m]+b[m]//2)//b[m]))
        if m in groups:
            insert(b)
        else:
            basis[m] = b
    for m in reversed(basis):
        b = basis[m]
        tail = {u: c for u, c in b.items() if u != m}
        r = reduce_by(tail, basis)
        assert all(key(u) < key(m) for u in r)
        r[m] = b[m]
        basis[m] = r
    return basis


def check(name, words):
    targets = [sub(trace((1,2,3)), trace((1,3,2)))]
    for x, y in ((1,2), (2,3), (3,1)):
        targets.append(sub(trace((x,y,-x,-y)), {(): 2}))
    for mask in signs(words):
        rows = equations(words, mask)
        sizes = []
        for stage in range(5):
            basis = triangular(rows)
            sizes.append(len(basis))
            if all(not reduce_by(p, basis) for p in targets):
                break
            rows = list(basis.values())
            for m, p in basis.items():
                if len(m) <= 3:
                    rows.extend(mul(p, {(i,): 1}) for i in range(1,8))
        else:
            raise AssertionError((name, mask, sizes))
        print(name, "mask", mask, "pivots", sizes, "all four identities verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check("class 5, D", cover5())
    check("class 1, J", cyclic1())
