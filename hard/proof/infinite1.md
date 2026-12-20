# Class 1 is infinite

The [Lean formalization](../../lean/Last12/Class1.lean) proves the two-power theorem below and infinitude directly from the census relators. Its [proof guide](../../lean/triangles.md) explains the five finite calculations checked with Lean's native compiler. The Python check is independent.

**Theorem, computer-assisted.** In
$$
 T=\langle x,y,z\mid xy^3=z^2,\quad yz^3=x^2,\quad zx^3=y^2\rangle
$$
take any two different generator names $u,v$. Then
$$
 \boxed{\qquad u^r v^s=1\quad\Longrightarrow\quad r=s=0.\qquad}
$$
In particular the generators have infinite order. Their cyclic subgroups have pairwise trivial intersection.

The census presentation [on line 2882](../../results/class12.txt#L2882) is
$$
 \Gamma=\langle a,b\mid a^3,\quad a b a b^3 a b^{-2}\rangle .
$$
It is the split extension of $T$ by the shift of order three. Set $x=b$, $y=aba^{-1}$ and $z=a^{-1}ba$. Moving the three copies of $a$ to the right in the second relator gives $yz^3x^{-2}$. Conjugate to get the other two relators. Conversely the shift on $T$ gives the displayed presentation. Thus **the second generator of class 1 has infinite order**. The [perfect kernel](class1.md) of the quotient of order 2,294,218,080 is infinite.

There is a further consequence for the fractional Fibonacci group $F^{1/5}(3)$, defined by $X^5Y=Z^5$ and its cyclic shifts. By [the four-sheet embedding](sheets.md), $x,y$ map to $X^{-2},Z^{-2}$. A relation $X^r Z^s=1$ implies $X^{-2r}Z^{-2s}=1$ by taking powers of $X^r=Z^{-s}$. Hence the same theorem holds for $F^{1/5}(3)$.

## How to check the calculation

Run the following from the repository root with Python 3 and assertions enabled.

~~~sh
python3 -B hard/proof/search/crown1/verify.py
~~~

The [verifier](search/crown1/verify.py) uses only the standard library and [a table of integers](search/crown1/prices.txt). It checks all needed inequalities from the local rules below. It does not require the optimizer used to find the table. All charges are in units of $1/Q$, where $Q=100000000$.

The idea is to rule out a spherical diagram by Euler's formula. A four-valent vertex needs two units of curvature. Its neighbors can sometimes cover this expense only if we account for several vertices together. The two patches we use have 16 and 15 faces. They have the same six units of curvature to pay for, although one has a closed rim of six sectors and the other has just four uninterrupted sectors.

## The sphere

Use colors $1,2,3$ for $x,y,z$, respectively. Regard these as cyclically ordered, and write $i\oplus j$ for bitwise exclusive or. The triangular labels have the following entries.

| Label | $x$ | $y$ | $z$ |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1 | 3 | -2 |
| 2 | -2 | 1 | 3 |
| 3 | 3 | -2 | 1 |

Each row gives a relation in the order $x,y,z$. Consider an oriented triangulated sphere, initially allowing multiple edges. Each face has all three colors and one label. Its sign is positive if the colors in oriented order are $1,2,3$ up to cycling, negative otherwise. Signs alternate at a vertex. Sum the signed entries in its column, calling the vertex **exceptional** if the sum is nonzero.

Suppose the theorem fails. We first construct such a sphere with one or two exceptional vertices, adjacent if there are two. Label 0 plays the role of an empty relation. We also need the converse construction.

Take a graph with the three colored vertices, a loop at each and the three edges of a triangle. Attach four disks. Each goes around the triangle, traversing the indicated loop power at each vertex. Contracting a spanning tree and using row 0 to eliminate the remaining connecting edge gives $T$. The relation in question is a null loop using powers at two vertices and their connecting edge forward and back.

Express this loop as a product of conjugates of the four attaching loops and their inverses. This gives a sphere with one distinguished disk for the loop and signed disks for the indicated rows, the complement mapping to the graph. For example cut the punctured sphere along the conjugating paths and fill the resulting freely trivial loop in the graph. At a regular interior point of each connecting edge take inverse images in the complement and thicken the resulting disjoint arcs and circles to bands. One can work piecewise linearly. Each ordinary disk meets three bands and the distinguished disk meets two. Each remaining region has a single color and retracts in the target to that loop, so the total signed exponent over all its boundary components vanishes.

Cap each boundary circle of every connected component of disks with bands separately. These are spheres by planarity. On an ordinary component the dual faces are triangles and the caps give colored vertices. To see what happens with several components, the incidence graph of the components and remaining regions is a tree, since every common boundary circle separates the original sphere. Work from the leaves toward the distinguished component. If a component away from the root has zero sums on all caps except possibly the one toward the root, either that last sum is nonzero and we have the desired sphere, or the component contributes zero to its parent region. A band circle alone contributes zero. The region sums give the induction. At the root, all sums vanish counting the distinguished disk. Suppress the latter, joining its two bands. Its two loop powers now give the exceptional sums up to sign, at the ends of one edge. If the distinguished disk were alone with a band to itself both powers would have been zero.

Conversely, in **any** such sphere put the indicated loop powers at truncated corners of each triangle and map each triangle to its disk. Fill in the ordinary vertices, where the sums vanish. With one exceptional vertex the remaining surface is a disk. With two it is an annulus, and the edge joining them gives a path between its boundary circles. Thus a lone sum gives a power relation, and two sums give a relation between powers in $T$. This remains true when passing to a different minimal sphere.

### Exceptional degrees

Each nonzero sum has absolute value at least 228. Here are two small checks, also performed by [powers.py](search/crown1/powers.py).

* In a right permutation action put $a=(2\,3\,4)(5\,6\,7)$ and $b=(1\,2\,4\,7)(3\,5\,6)$. The above $x,y,z$ satisfy the relations, have order 12, and their cyclic groups intersect pairwise trivially.
* Work in $\mathbb F_{11}[t]/(t^3+2t^2-3t-1)$. Write $(d,e)$ for the map $r\mapsto dr+e$ with ordinary composition. Put $u=-t$, $v=-t^7$, $w=-t^{11}$. Use
$$
 x=(u,0),\qquad y=(v,1),\qquad z=(w,1+v).
$$
These maps satisfy the relations, have order 38 and their cyclic groups also intersect pairwise trivially. One can check by listing the powers, using $t^3=1+3t-2t^2$.

Consequently both exponents in a relation are divisible by $\operatorname{lcm}(12,38)=228$. Double every entry in the triangular table and subtract one. Around any vertex this doubles the signed sum. The new column at color 1, in label order, is
$$
 f_1=(-1,1,-5,5).
$$
The other columns are obtained by cycling the nonzero labels and colors together. Each exceptional vertex now has absolute sum at least 456, hence degree at least **92**.

## Minimality and marks

Minimize in order the number of triangles labeled 0, the total number of triangles, and the negative of the number of vertices of degree four. Equivalently, maximize the last count once the first two costs are fixed. If there are two exceptional vertices, protect their joining edge.

The graph is simple. Cut along two parallel edges and identify the two edges on each side to obtain two smaller spheres. One side has no exceptional vertex in its interior, by adjacency. If one of its two sums at the cut is nonzero, use that sphere. Otherwise the other sphere preserves the original sums. Either choice contradicts minimality. Loops are excluded by the colors. All degrees are even. A degree two would now give the two-face sphere, which cannot have our exceptional vertices.

Across an unprotected edge the labels differ. Otherwise cancel the two faces and sew the matching sides, identifying their opposite vertices. Their sums add, and as they have the same color at most one was exceptional. An edge between two exceptional vertices survives. These comparisons are allowed to produce multiple edges.

Call vertices of degrees four and six **fours** and **sixes**. All others are **high**. Use $f_i$ for the centered column at color $i$. We have $f_i(s\oplus i)=-f_i(s)$.

At a four the labels are $0,1,2,3$ once each. At every gap facing color $j$ from a four of color $i$, the two labels differ by exclusive or $j$ throughout (type E) or by $i\oplus j$ throughout (type D). This follows by listing the reduced four-letter words of zero alternating sum. The function `four` in [stars.py](search/crown1/stars.py) checks the list. At type D we may add $i$ by exclusive or to all four labels. At each neighbor of color $j$ this replaces the affected pair $(a,b)$ by $(b\oplus j,a\oplus j)$, preserving its signed difference. At type E this prescription fixes the labels. A flip preserves all three costs.

Two adjacent fours would both have to be D, and flipping one forces equal consecutive labels at the other. This too is checked in `four`. Thus the flips are independent. On a face containing a four put the sorted list of its two labels before and after the flip, retaining the repetition for type E. A **plain** face has no four and gets a singleton list. Across every unprotected edge between vertices other than fours the two lists are disjoint. Any choices there are attainable simultaneously by flipping distinct fours.

There is one more general test. Let a plain face of label $s$ have no protected edge. For color $i$ let $R_i$ be the list on the other side of the edge opposite that color. If $s\oplus i\in R_i$ for all three colors, then
$$
 \#\{\text{sixes on the face}\}\ \le\ \#\{i:|R_i|=2\}.
$$
Indeed realize those three labels simultaneously. Replace the four faces by the complementary half of an octahedron, with the same middle label now joining the outer apices, and the same three labels opposite the respective colors. The new middle face retains its sign. At each old middle vertex the two flanking entries are opposite and cancel. The single new entry with opposite sign gives the same contribution. At each apex the calculation reverses. The six vertices are distinct by simplicity and the colors. The two face counts are unchanged. Middle degrees fall by two and apex degrees rise by two. The claimed inequality follows from the maximal number of fours.

## Three disk replacements

A **star** records the face lists in cyclic order, with gap $t$ just before face $t$. Gap $t$ is marked when its neighbor is a four. At a four the marks are all zero. At a non-four the marks pair the two faces on their sides. These pairs and the remaining plain faces partition the list into blocks.

Normalize an eight to color 1 by cycling colors and nonzero labels. At a gap facing a six of color $j$ read the word of actual labels $u$ at the eight starting just after this gap. At the six read $v$ starting just after the gap back to the eight. Use the same sense around both vertices, allowing either sense simultaneously. The following configurations cannot occur.

| $j$ | $u$ | $v$ | Additional condition | Old zeros, area | New zeros, area |
|---:|---|---|---|---|---|
| 2 | `02103123` | `310310` | Gap 7 at the eight is marked | 4, 13 | 4, 11 |
| 2 | `13012032` | `201201` | None | 4, 12 | 2, 12 |
| 3 | `01301021` | `103030` | None | 5, 12 | 3, 12 |

Here is the entire local certificate. Use interior vertices $A,B$ of colors $1,j$. In cyclic order the neighbors of $A$ are $B,0,1,2,3,4,5,6$, and those of $B$ are $A,6,7,8,9,0$. The labels of the two fans are $u,v$, including their two common faces. In the first case include the fourth face at vertex 6, namely $(6,5,7)$ with label 0. The other three labels there are $2,3,1$. This takes 6 off the boundary.

Number the remaining boundary positions from 0 in the indicated order, then number two new interior vertices, using lower-case `a,b` for 10,11. In the following rows the first string gives vertex colors in order. Each subsequent block gives three vertices of an oriented triangle and its label.

~~~text
32323213112  8013 8120 2560 2390 3493 4591 5292 67a0 78a3 82a2 26a1
323232313112 9012 9121 5671 2571 23a0 34a3 45a1 52a2 78b1 89b2 92b3 27b0
232323212113 5673 4571 01a1 12a3 23a0 34a1 4ba3 47b2 78b3 89b0 90b3 0ab0
~~~

[The disk check](search/crown1/moves.py) verifies the edge incidences, vertex links, Euler characteristic, colors, sums at every boundary position, zero sums at interior vertices and the stated improvements. We can replace each abstract disk before making any outside identifications of boundary points. The fans use distinct faces except for their specified common faces by simplicity. No interior vertex occurs again on the boundary, since that would repeat a neighbor in one of the fans. Even a repeated boundary vertex or boundary edge is harmless. The two disks are homeomorphic relative to the boundary and give equal sums position by position. The protected edge cannot be interior to the old disk.

Apply these exclusions after all attainable flips. To test a proposed reading check membership in every list and the pair type at each mark. At a marked gap toward color $k$ from color $i$, the exclusive or at the gap must be $i$ for E and $i\oplus k$ for D. For D this selects the two possible readings from the four combinations. Choices at the two stars agree whenever they agree on their two shared faces. Indeed any common neighboring four must see the two centers consecutively, since they have different colors and its neighbors alternate colors. It therefore meets their edge in one of these shared faces. For D, its label there determines the flip.

## Two patches

A plain triangle of label 0 can have an E of color $i$ across each opposite edge, with exterior lists $11,22,33$ in order. Here and below `11` denotes the repeated list $(1,1)$. Write $C_i$ for its corner of color $i$ and $E_i$ for the corresponding four.

In coordinates with $C_i$ of color 1 and the central face followed by the face of label 2, call the corner **rectangular** if it is a six with lists
$$
 (0,\ 22,\ 33,\ 0,\ 22,\ 33).
$$
The marks come between each 22 and 33. Select the following two patches.

* If all three corners are rectangular, take the full stars of the three E's and the three rectangular sixes.
* If two are rectangular and the third is an eight or ten of tag $-1$ as defined below, take the stars of the three E's and just the two rectangular sixes. Call the third corner $H$.

To define the tag, record labels $0,1,2,3$ in the vertex's own coordinates as $(-1,0),(1,0),(0,-1),(0,1)$. Take their alternating sum. At an eight or ten the tag is $-1$ for a nonzero vector and 0 otherwise. It suffices to check the first component, since the first plus five times the second vanishes. A flip interchanges two adjacent vectors and negates both, preserving their alternating contribution. All other high vertices, including exceptional ones, have tag $-3$.

### Shape and intersections

For any one of the E's cycle its color to 1. Starting with its label 0 in the sense from a neighbor of color 2 to one of color 3, its labels and neighbors are
$$
\begin{array}{c|cccc}
 \text{gap}&0&1&2&3\\ \hline
 \text{neighbor}& W_2&W_3&C_2&C_3\\
 \text{label after gap}&0&3&1&2 .
\end{array}
$$
The $W$'s here are local names for the two rim positions contributed by this E. This table follows from type E, since it sees label 1 between $C_2,C_3$. It also shows that each rim position of color $i$ sees 0 and $i$ in succession and is adjacent to a four. It can be neither a four nor a rectangular six.

A rectangular six sees two central neighbors, two E's, and two rim positions. Its one face beyond the central triangle and the E stars is plain with label 0, joining these latter positions. Thus the three E stars contribute twelve faces, the center one, and the rectangular sixes another three or two. There are **16 or 15 faces**, with three fours in the interior in either case. In the 16-face case the six rim positions form a cyclic walk. Each sees the three consecutive labels $0,i,0$ with exactly one of the two internal gaps marked. In the 15-face case we omit one outer triangle of this pattern, retaining $H$ on the boundary. Four positions still have these three-face sectors. At each of the two ends the pair belongs to the adjacent E. At $H$ we see the two pairs flanking the plain central face.

These prescriptions are unambiguous even if rim positions coincide.

* Each E determines the central face, since it sees its own color as a label just once and must have the central face beyond that side.
* At a rectangular six the other plain 0 has two rim positions as neighbors. Neither can be rectangular. Thus this six cannot be interior to a second selected patch, which would require at least one other rectangular corner there.
* An interior vertex is a four or a rectangular six. No boundary position can be one. Every patch face contains an interior vertex, so distinct patches share no faces. Within a patch the E stars are face-disjoint, and the extra faces at the sixes are distinct since their other vertices are rim positions. Consequently charges at a repeated vertex use disjoint sectors. We do not need the boundary walk to be simple.

## Accounting

We use signed charges. A negative charge reverses the transfer. All expenses are at vertices other than fours. First describe the ordinary rules, then the changes inside a patch. The protected edge will be treated last.

1. Each paired block pays its four directly. Call this charge `S` if the payer is a six and `H` if it is high.
2. At a plain singleton the vertex pays a charge `q` to the face.
3. Replace all payments inside a selected patch by payments to the patch as a whole. Its interior sixes pay nothing. Each full rim sector $0,i,0$ pays one charge `X` in place of its two blocks. For a 15-face patch also retain the numerical values of the two usual direct charges at the ends, the two direct charges at $H$, and its central `q`, all now going to the patch. This gives six terms for 16 faces and nine terms for 15 faces.

A four outside the selected patches must receive at least two. A plain triangle outside them must receive at least zero. Either selected patch must receive at least six, paying for its three interior fours. Each ordinary vertex of degree $n\ge6$ can afford $n-6$. An interior six has exactly this budget of zero.

Here is what information determines a charge. The precise integer keys, including all changes of coordinates, are in [charges.py](search/crown1/charges.py). The [verification notes](search/crown1/README.md) specify the encoding.

* For a direct payment take the four as color 1 and start at the gap toward the payer. Record the payer color and tag, using 1 as the tag of a six. Record the full marked star of the payer if it is a six, otherwise that of the four. At the two neighbors flanking the payer around the four, record their high tags or full marked six-stars, anchored toward the four. For a high payer also record the exterior lists on the two flanking rim edges. Use the same value in either sense around the four. At the paying vertex the two flanking neighbors are exactly those just after and before the pair, in that order. At these neighbors one moves the anchor one gap from the payer to the four. The exterior lists are just outside the pair.
* At a plain triangle record its label, the three vertex types and the exterior lists on the two sides incident to the payer. For a six use the three lists opposite the triangle in its star, read after normalizing the six to color 1 and the triangle to positive orientation. For a high vertex use its tag. Include the third exterior list if either other vertex is a six, since it is then visible in that six's star. All data are normalized to the payer's color.
* At `X` direct the rim locally in decreasing cyclic color order. At an edge from color $i+1$ to color $i$ record the exterior list in the coordinates of $i$, whether the inner vertex of this edge is the four, and the two endpoint types in traversal order. For each endpoint use its high tag or its whole six-star starting toward the other endpoint, in its own colors. Read around the vertices in the sense that goes from the incoming to the outgoing edge through the sector. This sense agrees at both ends of every shared edge. The two successive edge records determine `X`.

In particular these charges have the same meanings at the two ends of each transfer. At a paying vertex we allow the ordinary rules even where we also test the patch rule. This ensures that the table covers the ordinary readings of such sectors as well.

## Checking all ordinary expenses

At an unmarked gap of a star, record either a high tag or the full six-star at the other end, with its initial gap pointing back. At a marked gap the four-star is determined. A neighbor's first and last lists must match the lists immediately before and after the gap. The two neighboring marks and the mark toward the center must agree as well.

For consecutive neighbors whose stars are known, the face across their common edge must have the same list and the same indication of a four at its far vertex from both viewpoints. If one star is known, it gives the exterior list. Check disjointness across the edge when neither endpoint is a four. On a visible plain triangle apply the octahedron test using the number of known sixes as a lower bound. If neither star is known no such extra test is made. The rules are given in `choices` and `compatible` in [stars.py](search/crown1/stars.py).

### Small degrees

For $n=6,8,10$ enumerate every reduced list of zero alternating sum at color 1, beginning at a gap toward color 2. Try all possible markings. They are nonconsecutive, the marked pairs must have the stated exclusive or, and the two lists at every unmarked gap must be disjoint. Factor out even rotations, reflection in a gap and flips. Test all possible neighbor records as above and exclude the three forbidden eight-six disks.

At the center, tile the cyclic list by ordinary blocks, optionally merging two blocks into a three-face sector whenever their lists give fixed labels $0,1,0$, the internal gaps have one mark, and the other internal gap faces a rectangular six. Any actual `X` is among these choices. For each block or sector form a matrix indexed by possible records at its initial and final gaps, retaining only pairs joined by allowed transitions inside it. The expense depends just on those two records and the center's star. Maximize the sum around the circle by fixing a starting index, keeping the best sum to each next index and requiring the final index to match. [The calculation](search/crown1/small.py) gives

| Degree | Marked stars | Stars with a choice of partition | Maximum expense |
|---:|---:|---:|---:|
| 6 | 37 | 49 | 0 |
| 8 | 347 | 405 | 2 |
| 10 | 3,316 | 4,034 | 4 |

### All larger degrees

For a payer of tag $-3$ use the same records and the following directed graph. A state at an unmarked gap specifies the color faced, the lists immediately before and after the gap, and the neighbor record. Include every possible single or paired block with its endpoint states and the local compatibility checks. Also include every allowed three-face sector by joining the appropriate two blocks. At a state the exterior list is a singleton, a repeated pair, or two labels differing by the color missing from the edge. All arcs have length $m=1,2,3$, cost $c$ from the charge table and displacement $d$ given by the alternating $f_1$-sum of their labels. Start with plus at a gap facing 2 and minus at a gap facing 3. The pair displacement is unchanged by its flip.

[The graph check](search/crown1/large.py) finds 748 states and 28,716 arcs. Every ordinary vertex of degree $n\ge12$ yields a closed walk of length $n$ and displacement zero. A potential $h$ from the table, in units of $1/Q$, satisfies $|h|\le1/2$ and, on every arc from $v$ to $w$,
$$
 D=\tfrac45m+h(w)-h(v)-c\ \ge\ 0 .
$$
This suffices for $n\ge30$. On a path of any length $l$ the total cost is at most $4l/5+1$.

For an even $n$ from 12 to 28 the required lower bound on the total $D$ is $6-n/5$. Here are details of the finite check, with all costs scaled by $Q$ in the code.

* Reverse a state by interchanging the two lists and reflecting any neighbor star in its initial gap. This involution $\rho$ negates $h$. Every arc has its reverse, from $\rho w$ to $\rho v$, with displacement $-d$ and the same length and cost, hence the same $D$. No displacement is zero.
* Start the circuit at a minimum partial displacement among its states. There must be an incoming negative step and an outgoing positive one. This leaves 84 states, or 42 up to reversal. Both traversals from this minimum have nonnegative heights.
* Starting at $v$ and $\rho v$, respectively, keep the least total $D$ by length, ending state and nonnegative height, up to length 15. This is a finite recursion by increasing length. In a circuit of length $2k$ there is a state at distance $k-1,k$ or $k+1$, since an arc has length at most three. Join complementary lengths at states $w,\rho w$ and equal heights. The equality of heights uses the zero total displacement.
* A partial path of length $r$ used in one of these halves can pertain only to a circuit of length at least $\max(12,2r-2)$. Discard it if its total $D$ already meets the bound for that length, since all further terms are nonnegative.

Every retained join passes. This proves the claimed expense bound for all ordinary vertices.

## Checking the receipts

[The receipt calculation](search/crown1/receipts.py) uses the same integer table. In an ordinary local configuration we can skip a proposed set of payments if one of its keys is absent. Indeed the expense checks require an entry for **every** possible payment, even before testing closure at the vertex. The large graph also covers each unprotected block of an exceptional vertex. In particular missing keys cannot describe an actual configuration with all those blocks unprotected.

For a plain face, try all exterior lists disjoint from its label and all combinations of the three vertex records giving entries for the payments. Apply the octahedron test. Identify the selected patches by the central label 0, the three specified exterior lists and the corner records. In the color-1 coordinates of a six the flanking lists are then 33 and 22, so the opposite triple $33,0,22$ identifies precisely the rectangular star. There are **54,133** remaining cases. The least receipt is zero.

For a four, try all compatible cycles of its four neighboring records. Each six determines the exterior lists next to it. On any remaining edge use all possible exterior lists disjoint from the list at the four. This gives **109,283** cases. The four direct payments total at least two in each.

Finally regard each `X` entry as an arc from its incoming to its outgoing rim record. Keep minima by endpoint, adding one arc at a time.

* For 16 faces we need the sum on a closed walk of six arcs. This holds for every starting record admitting such a walk. The minimum numerator is $600000000$.
* For 15 faces we need four arcs with two end conditions. Use the displayed table for $E_1$ above, after cycling the colors of each of the two relevant E's to that frame. The directed rim edge is from $W_3$ to $W_2$. If $C_2=H$ and $C_3$ is rectangular, $W_2$ begins the four sectors. Put the sum of the ordinary direct payments from $C_2,W_3$ on this starting record. If $C_3=H$ and $C_2$ is rectangular, $W_3$ ends the sectors. Put the corresponding sum from $C_3,W_2$ on that final record. Obtain these possibilities from the enumeration at fours, requiring the central 0 face across $C_2,C_3$. Minimize separately over all possibilities at each end. The two ends and four intervening arcs, plus the single central `q` from $H$, have minimum numerator **$600000067$**.

These bounds cover the six units at either patch. They use walks, with no distinctness requirement on rim records or positions.

## The protected edge and Euler's formula

If there are two exceptional vertices, at each of them replace the payment on each of the two sides of their joining edge by **eight**. The edge is an unmarked gap, never an internal gap of a three-face sector, since those point to an E and a six. Thus we have replaced two terms at each exceptional vertex. The rest of its payments form a path in the graph. With one exceptional vertex the whole circuit uses the graph, without any zero displacement assumption.

To see why the unprotected calculations still apply, any possible equality of opposite lists across the protected edge is between two high vertices. A third ordinary vertex sees two high neighbors there, so the compatibility test across that side is skipped. At an exceptional vertex the two blocks touching the protected gap were removed. A visible exterior triangle tested from two sixes has at least those two ordinary vertices. The disk exclusions use ordinary centers and preserve any protected boundary edge. Thus every retained expense is covered. A receipt involving the protected edge itself is dealt with directly below.

The table check gives the following lower bounds.
$$
 \text{direct}\ge-1,\qquad q\ge-2,\qquad X\ge-5/4 .
$$
Each face on the protected edge belongs either to an ordinary receipt or to one selected patch. Both ends pay eight toward that same receipt. A plain triangle therefore receives at least $16-2$, and a four at least $16-2$. In a patch with such replacements at least two of its at most nine terms have been replaced. At most one of the others is `q`, so the total is at least
$$
 16-2-6\cdot\tfrac54>6.
$$
This also handles a repeated protected rim edge. At an exceptional vertex of degree $n$ we have spent at most
$$
 \tfrac45 n + 1 + 16 < n
$$
by $n\ge92$.

Let $F$ be the number of fours and $e$ the number of exceptional vertices. Summing expenses and receipts, with all four contributions inside a patch counted by that patch, gives
$$
 2F < \sum_{\text{ordinary }v,\ d_v\ge6}(d_v-6)
       +\sum_{\text{exceptional }v}d_v .
$$
On a triangulated sphere $\sum_v(6-d_v)=12$. Substituting the last strict inequality gives $12<6e\le12$, a contradiction. This proves the theorem.
