"""Verify the integer certificate for class 1 using only standard Python."""

from charges import prices
from large import check_large
from moves import check_moves
import powers
from receipts import check_receipts
from small import check_small
from stars import FORBIDDEN


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    powers.permutations()
    powers.affine()
    print("Exceptional exponents are multiples of 228")
    FORBIDDEN[:] = check_moves()
    price, scale = prices()
    check_small(price, scale)
    check_large(price, scale)
    check_receipts(price, scale)
    print("Class 1 integer certificate verified")


if __name__ == "__main__":
    verify()
