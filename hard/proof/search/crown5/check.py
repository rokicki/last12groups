"""Check the class 5 discharging certificate with Python integers."""

from pathlib import Path

from affine5 import check_models
from balance import check_corners, check_edges
from coordinates import check_spokes, check_words
from disks import replacements
from high import generate
from longwalks import check_long
from prices import Expenses, Prices
from space import Space
from walk import Walks


def check():
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without Python optimization.")
    folder = Path(__file__).resolve().parent
    check_models()
    check_words()
    s = Space(*replacements(folder / "disks.txt"))
    check_spokes(s.keys[1:])
    long_pairs, unused = replacements(folder / "longdisks.txt")
    assert not unused
    print("Low records and edge types", len(s.records), len(s.keys) - 1, flush=True)
    p = Prices(folder / "prices.txt")
    lows, medium, states, large = generate(s, p.skips)
    x = Expenses(s, p)
    x.lows(lows)
    w = Walks(x)
    w.medium(medium)
    expanded, arcs = w.large(states, large)
    check_corners(x)
    check_edges(x, lows, medium)
    check_long(expanded, arcs, p.unit, long_pairs)
    print("Class 5 certificate verified.")


if __name__ == "__main__":
    check()
