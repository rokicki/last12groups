# A limitation of a weight test in class 1

[check_obstruction.py](check_obstruction.py) verifies [obstruct1.txt](obstruct1.txt) using only the Python standard library. Run `python3 -B check_obstruction.py`. This check is independent of the search software.

For the second presentation in [class1.md](../../class1.md), use the five $b$-positions of $b^3 t b^{-2} t^2$ as edge positions. Suppress degree-two vertices. The three resulting shapes are the cuts recorded at the start of the checker. A decorated face specifies its neighboring sides. The table is a multiset of 136 local vertex types with total multiplicity 139,348, using 51 distinct decorated face patterns.

The checker verifies two balances. Each decorated face has the same number of occurrences of each of its corners. Each directed side pairing has the same multiplicity as its opposite. Therefore corrections that only redistribute the allowed budget around such faces or across paired sides cannot change the sum on this multiset. The budget is 275,556, which is 3,140 short of the required 278,696. Thus the best possible lower bound in this model is at most $68889/34837<2$.

This is an exact obstruction to this family of inequalities. There is no assertion that the multiset is realized by a spherical diagram. Applying further disk restrictions or remembering additional information may remove it. The other programs in this directory explore those possibilities and the dual linear program.
