"""Check a shortening of the class 2 relator in the index-four subgroup.

The tables below record a single path. This script has no dependency on the
search code. See euclidean2.md for why the affine normal form is faithful.
"""
from itertools import product


def inverse(w):
    return w[::-1].swapcase().replace("D", "d")


def cyclic(w):
    # Cyclic reduction in C3 * C3, in the alphabet a, b and their inverses.
    while True:
        z = []
        for c in w:
            if z and c.lower() == z[-1].lower():
                if c == z.pop():
                    z.append(c.swapcase())
            else:
                z.append(c)
        if len(z) < 2:
            return "".join(z)
        if z[0].lower() != z[-1].lower():
            u = "".join(z)
            return min(v[j:] + v[:j] for v in (u, inverse(u)) for j in range(len(u)))
        w = "".join(z[1:] + z[:1])


def original():
    t = "aba"
    z = "b"
    for _ in range(3):
        z = inverse(z) + t + inverse(z)
    return cyclic(z + t + "A" + inverse(t))


def multiply(h, g):
    # Complex affine isometries in basis 1, zeta with zeta^2 = zeta - 1.
    a, b, i = h
    x, y, j = g
    for _ in range(i):
        x, y = -y, x + y
    return (a + x, b + y, (i + j) % 6)


ONE, D = (0, 0, 0), (1, 0, 3)
P, U = (0, 0, 2), (1, 0, 1)
E = {"p": P, "P": (0, 0, 4), "d": D, "u": U, "U": multiply(P, D)}


def evaluate(w):
    h = ONE
    for c in w:
        h = multiply(h, E[c])
    return h


def normal(w):
    # Represent a cyclic word by pairs (r exponent, following Euclidean word).
    j = next(i for i, c in enumerate(w) if c in "rR")
    pairs = []
    for c in w[j:] + w[:j]:
        if c in "rR":
            pairs.append((1 if c == "r" else 2, ONE))
        else:
            k, h = pairs.pop()
            pairs.append((k, multiply(h, E[c])))
    while len(pairs) > 1:
        # If the separating word belongs to <d>, move it past the next r.
        for j, (_, h) in enumerate(pairs):
            if h in (ONE, D):
                break
        else:
            break
        (k, h), (l, g), *rest = pairs[j:] + pairs[:j]
        v = multiply(h, g)
        if (k + l) % 3:
            pairs = [((k + l) % 3, v)] + rest
        else:
            if not rest:
                return [(0, v)]
            t, e = rest.pop()
            pairs = rest + [(t, multiply(e, v))]
    return pairs


def same(w, target):
    # Find an explicit rotation, orientation and transfer of d across each r.
    reference = normal(target)
    n = len(reference)
    for v in (w, inverse(w)):
        data = normal(v)
        if len(data) != n:
            continue
        for i in range(n):
            a = data[i:] + data[:i]
            if any(x[0] != y[0] for x, y in zip(a, reference)):
                continue
            for bits in product([ONE, D], repeat=n):
                if all(multiply(multiply(bits[j], h), bits[(j + 1) % n]) == reference[j][1]
                       for j, (_, h) in enumerate(a)):
                    return True
    return False


PATH = [
    "rpdprdpRdprdPrpdrpdprdpRdprdpRdpd",
    "rpdprdpRdPRdpdpdrpdprdpRdprdpRdpd",
    "rpdprdpRdPRdpdpdrpdpRPdRdpRdpd",
    "rpdprPdPRdPdPdrpdrPdRPdP",
    "rpdprPdPRdPdPdrPdRpdrdPdP",
    "rpdprPdPRdPRpdrdprPdP",
]
MOVES = [(4, False), (7, True), (7, True), (5, True), (4, True)]


def verify():
    assert evaluate("ppp") == evaluate("dd") == evaluate("uuuuuu") == ONE
    assert evaluate("dP") == U and evaluate("du") == E["P"]
    assert evaluate("duu" + "u") == (1, -2, 0)
    assert evaluate("udu" + "u") == (2, -1, 0)
    w = original()
    assert w == "ABABabaBABABabaBabaBabaBABABabaBab"
    short = "ABABabaBABaBAbABAbABaBABabaBab"
    before, after = "BabaBabaBabaB", "ABAbABAbABA"
    tail = "ABABabaBabABABabaBABA"
    assert cyclic(before + inverse(after)) == cyclic("abaB" * 6)
    assert cyclic(before + tail) == w and cyclic(after + tail) == short
    print("PASS  closing word, cyclic lengths", len(w), len(short))

    # p = a, q = b = p^-1 d r.
    image = {"a": "p", "A": "P", "b": "Pdr", "B": "Rdp"}
    assert same("".join(image[c] for c in w), PATH[0])
    assert [len(normal(v)) for v in PATH] == [10, 9, 8, 6, 6, 6]
    for old, new, (j, twist) in zip(PATH, PATH[1:], MOVES):
        pos = [i for i, c in enumerate(old) if c in "rR"][j - 1]
        z = "URURU" if old[pos] == "r" else "ururu"
        if twist:
            z = "d" + z + "d"
        assert same(old[:pos] + z + old[pos + 1:], new), (old, j)
    print("PASS  substitutions, alternating pairs", [len(normal(v)) for v in PATH])

    a, z = "UU", "RuR"
    lhs = "r" + a + "r" + inverse(a) + z
    rhs = inverse(z) + inverse(a)
    assert evaluate("pdpd") == evaluate(a)
    assert same(PATH[-1], lhs + "p" + rhs)
    # Move p to the left. Check its defining word by free reduction in C6 * C3.
    definition = inverse(z) + (a + "R" + a) * 2 + z
    def reduce(s):
        stack = []
        for c in s:
            g = c.lower()
            k = 1 if c == g else -1
            if stack and stack[-1][0] == g:
                k += stack.pop()[1]
            k %= {"u": 6, "r": 3}[g]
            if k:
                stack.append((g, k))
        return stack
    assert not reduce(lhs + definition + rhs)
    assert not reduce(inverse(a) + (a + "R" + a) + a + inverse("Ruu"))
    print("PASS  final form and elimination of p and d")


if __name__ == "__main__":
    verify()
