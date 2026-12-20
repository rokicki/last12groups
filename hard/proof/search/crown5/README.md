# Verifying the class 5 curvature proof

Read the [mathematical proof](../../infinite5.md) together with this verifier. From this directory run

~~~sh
python3 -B check.py
~~~

Use Python 3.9 or later with assertions enabled. The verifier uses the standard library, reads three plain ASCII tables next to the script and writes only to the terminal. On the development machine it took about one minute on PyPy 3.10 and two and a half minutes on CPython 3.15. Their peak resident sizes were about 3.2 GB and 2.4 GB. No part of this check uses GAP or the numerical optimization software used to discover the certificate.

Success ends with `Class 5 certificate verified.` The verification covers the finite calculations in the proof. The diagram construction, the justification for the moves, and the deduction from Euler's formula are mathematical arguments in the text. The [Lean proof](../../../../lean/Last12/Class5.lean) independently verifies the entire argument, including the geometry, Euler count and finite calculations. The [Lean guide](../../../../lean/triangles.md) describes the six checks using its native compiler.

## What to check first

1. [affine5.py](affine5.py) checks a concrete image of the three generators and constructs all four 44-face spheres. It verifies their links, Euler characteristic, signed sums and separation by colored cosets. [coordinates.py](coordinates.py) cross-checks the centered columns, symmetry reduction through degree ten, four-star rules and viewpoints at the two ends of every edge.
2. [stars.py](stars.py) and [local5.py](local5.py) generate marked words, place neighbors, and implement the elementary local changes. [disks.py](disks.py) checks both sides of every suggested replacement.
3. [match.py](match.py) compares partial neighborhoods, propagates identifications of faces and tests for a matching tree in a model sphere. [groups.py](groups.py) identifies which low vertices are charged together and records the precise pairs of internal spokes and rim corners. [consistency.py](consistency.py) verifies additional exclusions for pairs of records.
4. [space.py](space.py) builds the low cases and the dictionary of edge codes. [high.py](high.py) builds the walk graphs and prunes unsupported edges.
5. [prices.py](prices.py) totals the low expenses. [walk.py](walk.py) adds the necessary memory to the high walks and verifies degrees eight and ten. [balance.py](balance.py) checks that all charges together have nonnegative sum. [longwalks.py](longwalks.py) verifies an integer inequality on every transition, then handles the shorter remaining lengths using the signed sums.

## Disk tables

[disks.txt](disks.txt) and [longdisks.txt](longdisks.txt) contain one JSON array per line. Its six fields are

1. the two or three center colors, in order
2. one actual word of labels at each center
3. one bit string of marked gaps per center
4. the positions of extra marked fours whose stars are included
5. the colors of the **new** interior vertices
6. the new triangles as `[u,v,w,label]` in oriented order.

All indices start at zero. The initial gap at each center points to the next center cyclically, with the same sense at every center. For triples the central face comes first. Rim positions follow the exposed links in order, starting just after the other center or centers in the first link. Adjoining a four with two faces present replaces its rim position by its opposite neighbor. Adjoining a four with three faces present removes that position. Renumber the final rim in order starting at zero, skipping deleted entries. The new interior vertices follow immediately.

There are 8,833 pair and 2,159 triple changes in the main table, then 52 more pairs. Each change is checked for its own strict improvement. Missing changes would simply leave more candidates to be tested.

## Integer table

[prices.txt](prices.txt) starts with the unit $Q=13\cdot10^{12}$. The remaining sections begin with a name on its own line. Indices of low records and high stars start at zero in generation order. The dictionaries of stars and neighbors use sorted tuples. A star is the tuple of sorted face lists followed by the tuple of marks. A blank high neighbor is the empty tuple. Low records distinguish choices of exterior lists. The degree-eight and degree-ten stars share one index sequence, after the preliminary split test. The dictionary of unsigned untagged edge descriptions starts at 1 in sorted order. A signed spoke is $w=\pm(16e+m)$ for edge index $e$ and degree mask $m$.

In the following table $i,j$ are record indices, $t,u$ are positions in the indicated records and $a,b$ are the magnitudes of a negative then positive spoke at one corner. An unpriced entry has value zero. The first three sections in the table give hints whose correctness is checked or whose cost is counted directly.

| Section | Fields | Meaning |
|---|---|---|
| `skip` | $i$ | Exclude a low record only after the tree or conflict test |
| `ban` | $i,t,j,u$ | Exclude a pairing only after the conflict, tree or third-corner tests |
| `except` | $i,t,u$ | Omit the rim payment at this low corner and check all possible deficits |
| `edge` | $\lvert w\rvert,v$ | Charge $v$ at the tail and $-v$ at the head |
| `low` | $i,t,v$ | Additional low price on an external edge |
| `member`, `single` | $i,t,v$ | Add to `low` according to membership in a group |
| `high` | $e,v$ | Additional price at the high end |
| `special` | $j,t,e,v$ | Override `high` at a particular star and spoke |
| `angle` | $a,b,v$ | Charge $v$ at this corner |
| `rim` | $a,b,v$ | Charge $v\ge0$ at the corner unless omitted, deduct it at a matching group |
| `apex` | $a,b,v$ | Nonnegative price at a low corner |
| `band` | $w,i,j,v$ | Here $i,j$ are the sorted magnitudes of the spokes on either side of $w$ |

## Reference counts

| Quantity | Count |
|---|---:|
| Low records before exclusions or tags | 109,871 |
| Untagged edge descriptions | 37,058 |
| Surviving unsigned external codes | 87,767 |
| Low singletons or groups with tags | 592,066 |
| Tight low cases | 179 |
| Transitions at eight and ten before adding memory | 4,525,298 |
| Longer transitions before and after adding memory | 145,124 and 346,414 |
| Triangle and double-four checks | 706,921 and 175,496 |
| Direct and third-corner pair exclusions | 106,512 and 2,352 |
| Additional low and high edge checks | 46,628 and 5,246 |
| Missing rim receipts ruled out | 5,886 |
| Over-budget closed walks at 12, 14 and 16 | 1,500, 22 and 14 |
| Over-budget closed walks at 18 through 24 | 0 |

Each over-budget walk satisfying the necessary signed-sum test is excluded by a cut or an explicit disk change. From degree 26 the potential inequality alone suffices.
