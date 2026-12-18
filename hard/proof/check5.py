#!/usr/bin/env python3
"""Check the substitutions in class5.md using just the defining relations."""
from search.peel import parse, normalize, red, rules, inv

rel = parse("xxxttXt")
g0 = parse("xTXTTxttXttX")
u = parse("xtX")
k = parse("Xt")
g = red(inv(u) + k + u)
proof = [
    ("XtXTTxttXttXtxTXTTxtt", "TTXXXT"),
    ("XXXTTxttXttXtxTXTT", "ttXtxx"),
    ("XXTxttXttXtxT", "xttXtx"),
    ("XtXTxTTxtt", "TTXXXT"),
    ("XXXTxTT", "ttXtxx"),
]


def check_steps(word, steps):
    w = normalize(word)
    for expected, right in steps:
        if w != parse(expected):
            raise ValueError(expected, w)
        replacement = parse(right)
        if replacement not in rules(rel)[w[0]]:
            raise ValueError("invalid relator substitution", right)
        w = normalize(replacement + w[1:])
    if w != ():
        raise ValueError("nonempty remainder", w)


def verify():
    check_steps(g0 + g0 + (1,), proof)
    check_steps(g0 + inv(g), proof[-2:])
    if g != parse("xTXXtxtX"):
        raise ValueError("bad conjugation")

    def cyclic(v):
        return sum(3 if i == 9 else -3 if i == -9 else 2*i for i in v) % 12

    if (cyclic(rel), cyclic(g0), cyclic(g), cyclic(k)) != (0, 11, 11, 11):
        raise ValueError("bad cyclic quotient")
    print("PASS  g0 = g = u^-1 k u, g^2 = t^-1, k = x^-1 t has order 12")


if __name__ == "__main__":
    verify()
