"""Check the four class 5 rows and the change of generators for class 12.

The equalities here use only free cancellation and cyclic relator equivalence.
The class 5 order calculation has a separate certificate in check5.py.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def inverse(w):
    return w[::-1].swapcase()


def reduce_word(w):
    stack = []
    for letter in w:
        if stack and stack[-1] == letter.swapcase():
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def substitute(w, **images):
    return reduce_word("".join(images[x] if x.islower() else inverse(images[x.lower()]) for x in w))


def cyclic(w):
    w = reduce_word(w)
    while len(w) >= 2 and w[0] == w[-1].swapcase():
        w = w[1:-1]
    return min(v[i:] + v[:i] for v in (w, inverse(w)) for i in range(len(w)))


def verify():
    rows = (ROOT / "data/pres12.txt").read_text().splitlines()
    labels = (ROOT / "hard/left.txt").read_text().splitlines()
    a3, main = rows[2894].split()
    assert a3 == "aaa" and main == "abaBBaBBB"
    assert labels[4] == rows[2894].swapcase()
    for line, a, b in [(34884, "A", "b"), (34888, "a", "B")]:
        first, second, last = rows[line - 1].split()
        assert (first, second) == ("aaa", "abbc")
        c = inverse(a + b * 2)
        assert substitute(second, a=a, b=b, c=c) == ""
        assert cyclic(substitute(last, a=a, b=b, c=c)) == cyclic(main)

    first, second, last = rows[27489].split()
    assert (first, second) == ("aaa", "abb")
    words = [substitute(w, a="tt", b="T", c="X") for w in (first, second, last)]
    assert words[:2] == ["tttttt", ""]
    rel = "xxxttXt"
    assert cyclic(words[2]) == cyclic(rel)
    # h=x^2 t, k=x^-1 t. The word h*(k^-1 t^-2 k)^-1 is the relator.
    h, k = "xxt", "Xt"
    assert reduce_word(h + inverse(inverse(k) + "TT" + k)) == rel
    assert substitute(h, x="b", t="BBa") == "a"
    assert substitute("BBa", a=h, b="x") == "t"
    assert cyclic(substitute(rel, x="b", t="BBa")) == cyclic(main)

    first, second, last = rows[27476].split()
    assert (first, second, last) == ("aaa", "abb", "acbccc")
    u3, w = labels[11].split()
    assert u3 == "AAA"
    assert substitute(last, a="a", b="BABBB", c="b") == ""
    assert cyclic(substitute(second, a="a", b="BABBB", c="b")) == cyclic(w)
    print("PASS  class 5 rows 2895, 27490, 34884, 34888 and class 12 row 27477")


if __name__ == "__main__":
    verify()
