"""Check the two elementary actions used at the exceptional vertices."""

from itertools import combinations
from math import lcm


def check(product, identity, triple, order):
    def power_list(a):
        out = [identity]
        for _ in range(order):
            out.append(product(out[-1], a))
        assert out.pop() == identity and len(set(out)) == order
        return out

    powers = [power_list(a) for a in triple]
    for i in range(3):
        x, y, z = (powers[(i + j) % 3] for j in range(3))
        assert product(x[1], y[3]) == z[2]
    for a, b in combinations(powers, 2):
        assert set(a).intersection(b) == {identity}


def permutations():
    def product(p, q):
        # Permutations act on the right. Keep the dummy point 0.
        return tuple(q[i] for i in p)

    a = (0, 1, 3, 4, 2, 6, 7, 5)
    x = (0, 2, 4, 5, 7, 6, 3, 1)
    a2 = product(a, a)
    y = product(product(a, x), a2)
    z = product(product(a2, x), a)
    check(product, tuple(range(8)), (x, y, z), 12)


def affine():
    # F_11[t] / (t^3 + 2 t^2 - 3 t - 1), constant coefficient first.
    zero, one, t = (0, 0, 0), (1, 0, 0), (0, 1, 0)

    def add(a, b):
        return tuple((x + y) % 11 for x, y in zip(a, b))

    def mul(a, b):
        c = [0] * 5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for i in (4, 3):
            c[i - 3] += c[i]
            c[i - 2] += 3 * c[i]
            c[i - 1] -= 2 * c[i]
        return tuple(x % 11 for x in c[:3])

    def product(a, b):
        # Compose r |-> a[0] r + a[1] after b.
        return mul(a[0], b[0]), add(a[1], mul(a[0], b[1]))

    powers = [one]
    for _ in range(19):
        powers.append(mul(t, powers[-1]))
    assert powers[19] == one
    u, v, w = (mul((10, 0, 0), powers[i]) for i in (1, 7, 11))
    check(product, (one, zero), ((u, zero), (v, one), (w, add(one, v))), 38)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    permutations()
    affine()
    print("Pairwise trivial intersections at orders 12 and 38")
    bound = lcm(12, 38)
    print("Exponents divisible by", bound)
    print("Exceptional degrees at least", 2 * ((bound + 4) // 5))
