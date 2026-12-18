# A free product inside class 12

Use the generators of [the census presentation](class12proof.md), with relators $a^3,ab^2,acbc^3$.

**Theorem.** Put $X=(cb^3)^4$. Then $\langle b,X\rangle$ is the free product $C_6 * \mathbb Z$ on the indicated generators. In particular
$$X,\quad bXb^{-1},\quad b^2Xb^{-2},\quad b^3Xb^{-3},\quad b^4Xb^{-4},\quad b^5Xb^{-5}$$
freely generate a subgroup of rank six.

A [shorter proof by counting turns](turns12.md) also gives a two-letter block for the involution $b^3$. The argument here treats multiple visits to a vertex directly.

There is a small check with positive integer weights.

~~~sh
python3 -B hard/proof/check12free.py
~~~

The [checker](check12free.py) needs only standard Python. The Lean proof of infinite order in [the original argument](class12proof.md) is separate from this stronger claim.

## 1. A word criterion for the auxiliary group

As before take indices modulo 24 and write
$$H=\langle e_i\mid e_i e_{i+1}e_{i+2}e_{i-5},\ i\in\mathbb Z/24\rangle.$$
A piece here means a positive word $e_j e_{j+13}\cdots e_{j+13(s-1)}$ of any length $s\ge 1$, or its inverse. In this note it need not be a common subword of relators.

**Criterion.** A nonempty cyclically reduced word that splits cyclically into pieces of length at least four, with at most one shorter piece, is nontrivial in $H$.

Suppose otherwise. Choose a counterexample with as few pieces $k$ as possible. Write $n$ for its number of letters. In particular $n\ge 4(k-1)+1$. Choose a planar filling with as few ordinary faces as possible, including the exterior as one more face on the sphere. There is no folded ordinary pair.

### Dealing with bridges

If an edge has the exterior on both sides, it is a bridge. In cyclic order the word is
$$e_i^\epsilon\, U\, e_i^{-\epsilon}\, V.$$
Both $U$ and $V$ are closed subpaths of the boundary, hence trivial in $H$. They are both nonempty by cyclic reduction. The two displayed letters belong to different pieces. Choose a side that contains no short piece among the whole pieces strictly between the displayed letters.

Cyclically reduce this side. Its two end fragments cancel against one another until at least one is exhausted. Indeed, the first letter after $e_i^\epsilon$ within its piece and the last letter before $e_i^{-\epsilon}$ within its piece are inverses, and the same is true successively as long as both fragments last. Empty fragments are allowed. This leaves at most one partial piece in addition to whole long ones. Any further cancellation across the join also consumes one of the two end pieces completely, or stops as soon as the letters do not match. This follows from the same fixed step 13 for all the pieces. In particular at most one piece can remain shorter than four. The cyclic reduction is nonempty because we started with a nonempty freely reduced subword. It has at most $k-1$ pieces. This contradicts minimality.

## 2. Closed and open vertex walks

Mark the $k$ junctions between pieces, including the wrap, even if adjacent pieces could be combined. A vertex at which any junction occurs is called marked. There are at most $k$ marked vertices.

Suppress degree-two vertices between ordinary faces as in [the proof for powers](class12proof.md). No degree-one vertex is possible. An unmarked vertex on the exterior cannot have degree two, since 13 differs from every ordinary step $1,1,-7,5$. All exterior arcs still have one letter. At unmarked vertices the corners alternate in sign and the degree is at least four. Indeed ordinary faces have a constant sign and the exterior is of constant sign locally away from its junctions. This reasoning allows repeated visits to a vertex.

Keep the original ten interior tags, weights and budgets. Give every exterior side tag 10, budget **5**, and the following symmetric row and column.

~~~text
       0  1  2  3  4  5  6  7  8  9 10
10    44 44 42 64 42 -- 24 -- 42 64 --
~~~

The first digit is the weight of the initial endpoint and the second is the weight of the terminal endpoint, in the positive direction of the edge labels. Their sum never exceeds the sum of the side budgets. The closed walk check with step 13 gives minima 12, 12, 12, 14 in degrees 4, 6, 8 and 10. All weights are positive. Hence every unmarked vertex has weight at least 12.

At each marked vertex cut its cyclic walk at **each marked corner**. This gives $k$ open walks in total, each starting and ending at exterior tag 10. Between their ends the crossings alternate between initial and terminal endpoints. For a terminal crossing from $i$ to $j$ use the second digit at $(i,j)$. For an initial crossing use the first digit at $(N(i),N(j))$, with $N$ the successor in positive face order. At an end of the walk use $N(10)=10$ regardless of the sign of the next piece.

The open walk check ignores residues and allows intermediate visits to tag 10. The following are the minimum weights, arranged by the types of the first and last crossings.

| First crossing | Last initial | Last terminal |
|---|---:|---:|
| Initial | 9 | 8 |
| Terminal | 8 | 7 |

It suffices to check lengths 1 through 9 because the smallest endpoint weight is 1. In particular each walk contributes at least $9/2$ for each initial end and $7/2$ for each terminal end. Taken over all walks there are exactly $k$ ends of each kind. Each piece has one initial and one terminal end in the positive edge directions, even for a negative piece. The total contribution from marked vertices is therefore at least $8k$.

## 3. The length bound

Let $v,e,f$ count vertices, arcs and ordinary faces after suppression. Then $v-e+f=1$. The sum of the ordinary perimeters is $2e-n$. The bounds just proved give
$$12(v-k)+8k\ \le\ \text{total weight}\ \le\ 6(2e-n-2f)+5n.$$
Thus $n\le 4k-12$, contrary to $n\ge 4k-3$. This proves the criterion.

## 4. Back to the census generators

Map into $H\rtimes C_{24}$ by $b\mapsto t^4$, $c\mapsto e_0t$, where $t e_i t^{-1}=e_{i+1}$. This is the map verified in [section 1 of the original argument](class12proof.md). In particular $b$ has order exactly six.

Read a cyclically reduced free product word in $b,X$. A pure power of $b$ is already detected. Otherwise split the powers of $X$ into single letters $X^{\pm1}$. Each $b^d$ adds $4d$ to the current offset. Starting at offset $j$, a positive $X$ writes $e_j e_{j+13}e_{j+26}e_{j+39}$ and adds 52 to the offset. A negative $X$ writes $e_{j-13}^{-1}e_{j-26}^{-1}e_{j-39}^{-1}e_{j-52}^{-1}$ and subtracts 52.

For an identity the final offset must be zero. In this case the resulting word of pieces is cyclically reduced. Cancellation can occur only at opposite consecutive signs, and across an intervening $b^d$ this requires $4d=0$ modulo 24. That would mean the two opposite letters of $X$ already cancelled in free product normal form. This applies across the wrap as well. The criterion now excludes the identity.

Finally any reduced word in the six displayed conjugates can be grouped into nonzero powers of consecutive equal conjugates. Distinct adjacent indices give nonidentity intervening powers of $b$, so the word survives in free product normal form.
