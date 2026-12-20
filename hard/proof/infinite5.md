# Class 5 is infinite

The [Lean formalization](../../lean/Last12/Class5.lean) proves the two-power theorem below and infinitude directly from all four census presentations. Its [proof guide](../../lean/triangles.md) explains the six finite calculations checked with Lean's native compiler. The Python check is independent.

**Theorem, computer-assisted.** Put
$$
 T=\langle x,y,z\mid x^2y^3=z,\quad y^2z^3=x,\quad z^2x^3=y\rangle.
$$
If $u,v$ are distinct generator names, then
$$
 \boxed{\quad u^r v^s=1\ \Longrightarrow\ r=s=0.\quad}
$$
In particular $x,y,z$ have infinite order and their cyclic subgroups have pairwise trivial intersection.

This settles all four census rows of class 5. In the two-generator row [2895](../../results/class12.txt#L2895), the group is
$$
 W(-2,-3)=\langle a,b\mid a^3,\quad ab\,ab^{-2}\,ab^{-3}\rangle.
$$
Rotate the second relator and put $x=b^{-1}$. It becomes $a x^2 a x^3 a x^{-1}$. With $y=axa^{-1}$ and $z=a^{-1}xa$, moving the three copies of $a$ to the right gives $y^2z^3x^{-1}$. Conjugating gives the other two relators of $T$. Conversely, adjoining the shift of order three to $T$ and eliminating $y,z$ recovers the displayed presentation. Thus $T$ embeds as the kernel of the map killing $b$.

Here are the substitutions for the other three rows, with capitals denoting inverses.

* In [27490](../../results/class12.txt#L27490), `aaa abb acBCCC`, put $t=b^{-1}$ and $d=c^{-1}$. Then $a=t^2$ and the two remaining relations are $t^6=1$ and $d^3t^2d^{-1}t=1$. Put $h=d^2t$, $k=d^{-1}t$. The latter relation gives $h=d^3k=k^{-1}t^{-2}k$, so $t^6=1$ is equivalent to $h^3=1$. Substituting $t=d^{-2}h$ in the other relation gives $hd\,hd^{-2}\,hd^{-3}=1$ up to rotation. This is row 2895 with $(a,b)=(h,d)$. In particular **$c$ has infinite order**.
* In [34884](../../results/class12.txt#L34884) and [34888](../../results/class12.txt#L34888) eliminate $c=b^{-2}a^{-1}$. The last relators become $ab^{-1}ab^3ab^2$ and $ab^{-1}ab^2ab^3$, respectively. In the first, invert $a$, then invert the relator and rotate it. In the second, invert $b$. Both give row 2895. The generator $b$ has infinite order in each.

## The calculation

Run from the repository root with a recent Python 3 and assertions enabled.

~~~sh
python3 -B hard/proof/search/crown5/check.py
~~~

The [verifier and its three data files](search/crown5/README.md) use only the standard library. It checks explicit disk changes and integer inequalities. No solver output about optimality or feasibility is needed.

The proof assumes a power relation and produces a triangulation of the sphere. The key choice is to allow nonzero multiples of 52 at **any** vertex while retaining a nonzero total in at least one color. This makes local changes possible everywhere. A particular 44-face sphere with all sums zero then gives a way to rule out neighborhoods even when the known faces do not form a disk. Finally the checker bounds the curvature by grouping a few special vertices and charging across edges and triangles. The bound covers all degrees.

## A sphere with nonzero totals

Write $g_1=x,g_2=y,g_3=z$. Give each triangle vertices of colors $1,2,3$, and a label $s$. Its entries $e_i(s)$ are as follows.

| $s$ | $x$ | $y$ | $z$ |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 2 | 3 | -1 |
| 2 | -1 | 2 | 3 |
| 3 | 3 | -1 | 2 |

On an oriented sphere use sign $+$ if the oriented colors are in cyclic order and $-$ otherwise. The signs alternate around every vertex. Let $b_v$ be the signed sum of entries in its color column, and let $S_i$ be the sum of $b_v$ over color $i$. We allow parallel edges.

### A small affine image

Work in $\mathbb F_3[t]/(t^6-t^2+1)$ with ordinary function composition. Set
$$
 x(r)=tr,\qquad y(r)=t^9r+1,\qquad z=x^2y^3.
$$
These maps satisfy the three equations of $T$, have order 52, and their cyclic groups intersect pairwise trivially. The function `powers` in [affine5.py](search/crown5/affine5.py) checks this by multiplication and listing powers. Thus in any relation as in the theorem both exponents are divisible by 52.

### Passage to a sphere

Suppose the theorem fails. First we produce a sphere with either one nonzero $b_v$, or two nonzero $b_v$ at vertices joined by an edge.

Make a graph with three colored vertices, a loop at each vertex, and three connecting edges forming a triangle. Attach one disk for each row, going around in color order and reading the indicated loop powers at the vertices. Contracting a spanning tree and using row 0 to eliminate the remaining connecting edge gives $T$. The relation in question is a null loop using two loop powers and the connecting edge between them forward and back.

Use an expression as a product of conjugates of attaching words and their inverses. This gives a sphere with a distinguished disk for the null loop, ordinary signed disks for the rows, and the complement mapping to the graph. For example, cut the punctured sphere along the conjugating paths and fill the resulting freely trivial loop in the graph. Take inverse images of a generic interior point of each connecting edge and thicken the resulting disjoint arcs and circles to bands. This can all be done piecewise linearly. Each ordinary disk meets three bands, the distinguished one two. Each remaining region maps to the loop of a single color after retracting the edge stubs. Hence its signed total over all boundary circles vanishes.

Cap the boundary circles of each connected component of disks and bands separately. This gives spheres by planarity. In the dual, the ordinary disks give triangular faces, the bands give edges and the caps give colored vertices. The incidence graph of the components and remaining regions is a tree, since each common boundary circle separates the original sphere. Root it at the component containing the distinguished disk. Working in from the leaves, all sums on the caps away from the root are zero unless we have already found a sphere with just one nonzero sum. If the remaining cap has a nonzero sum we have such a sphere. Otherwise it contributes zero to the next region. A lone circular band always contributes zero.

At the root all sums vanish counting the distinguished disk. Suppress it by joining its two bands. The two ends of this edge now have sums given, up to sign, by the two exponents. If the disk had only a self-band, both exponents would have been zero.

In the one-vertex case the nonzero sum gives a power equal to 1 in $T$. Indeed insert the indicated loop powers at the truncated corners of every triangle and fill each by its row. Fill in all vertices of sum zero. The remaining surface is a disk with that power as boundary. Consequently the affine image applies both here and in the two-vertex case.

### Minimality

We may now choose from **all** such labeled spheres satisfying
$$
 52\mid b_v\quad\text{for every vertex }v,\qquad
 (S_1,S_2,S_3)\ne (0,0,0)\quad\text{over the integers}.
$$
The preceding construction ensures a nonzero total because any two exceptional vertices it produced have different colors. Minimize area (number of faces), then in order maximize the number of faces labeled 0, the number of fours, the number of sixes, and the number of eights. Here a four is a vertex of degree four, and similarly for the other degrees. Call vertices of degree at least eight high.

Subtract one from every table entry. This changes no vertex sum since signs alternate. Write $f_i(s)=e_i(s)-1$, so in label order
$$
 f_1=(-1,1,-2,2).
$$
Cycling the colors and the three nonzero labels together gives the other columns. A vertex of nonzero sum has degree at least 26, since each summand has magnitude at most two. In particular the area is at least 26.

### Midpoints, simplicity and cancellation

Put an element of the affine image at every edge midpoint. Start with the identity at one midpoint. Passing to the next midpoint around a face in **positive color order** at a corner $i$ of label $s$, multiply on the right by $g_i^{e_i(s)}$. Use the inverse for the reverse step. This uses the original entries. Products around each triangle and each vertex are trivial, by the relators and the vertex congruences. These are the cells of the medial graph on the sphere, so the assignment is consistent and unique up to common left multiplication. At a vertex of color $i$ the incident elements are in a single left coset of $\langle g_i\rangle$.

Two parallel edges must have equal midpoint elements, by trivial intersection in the affine image. Thus in each sector between them the sum at either end is divisible by 52. Cut along the two edges and close each bigon by matching its boundary edges. The two smaller spheres satisfy the congruences and their vectors of totals add to the original one. At least one is admissible, a contradiction. Loops are impossible by color. Thus the graph is simple. Degree two would now give just the two-face sphere, also impossible. All degrees are even.

Two faces across an edge have different labels. Otherwise remove both and sew the two pairs of corresponding sides, merging their opposite vertices. The opposite vertices are distinct by simplicity and area. Their sums add. The sums at the ends of the edge are unchanged, and the totals are preserved. This contradicts the minimum area. Comparison spheres may have parallel edges. **There is no edge to protect**, even if both endpoints have nonzero sums.

## Local changes

### Four-valent vertices

Write $\oplus$ for bitwise exclusive or on $0,1,2,3$. Then $f_i(s\oplus i)=-f_i(s)$. At a four the labels are exactly $0,1,2,3$ in some order. In fact the alternating sum of the four centered entries vanishes and consecutive labels differ. The only repeated sum of two entries from $\{-2,-1,1,2\}$, disregarding order, is $0=(-2)+2=(-1)+1$. Hence opposite labels differ by $\oplus i$ at color $i$.

Across a spoke to color $j$, the two labels differ by exclusive or $j$ everywhere (type E), or by $i\oplus j$ everywhere (type D). Indeed the two possible differences alternate, as does $j$. At a D four replace all four labels $s$ by $s\oplus i$. This **flip** preserves the center sum. At the neighbor it replaces a pair $(a,b)$ by $(b\oplus j,a\oplus j)$, preserving the signed difference. At E the latter prescription fixes the pair. All minimizing counts are unchanged.

Adjacent fours would have to be D at both ends, since only the difference $i\oplus j$ is allowed by both. Flipping one changes the two common labels into the opposite labels at the other, in the order that makes consecutive labels equal there. Indeed at the first four the changed labels are obtained by adding its color, and at the other this is the exclusive or across either neighboring gap. This is impossible. [The coordinate checks](search/crown5/coordinates.py) include this four-letter calculation.

The flips are independent. Give a face containing a four the sorted list of its two possible labels, with a repetition at E. A **plain** face, containing no four, has a singleton list. At a vertex mark each gap (spoke) to a four. Such a mark pairs the two faces on its sides. At a non-four of color $i$ the two labels at a mark toward color $j$ differ by $i$ or $i\oplus j$ and the flip acts by
$$
 (a,b)\longmapsto (b\oplus i,a\oplus i).
$$
Across an edge with neither end a four the two lists are disjoint. The opposite vertices are distinct, so any two choices there can be made simultaneously and equal labels would cancel.

### The octahedron

Consider a plain triangle of label $s$. Suppose the exterior list across the edge opposite color $i$ contains $s\oplus i$, for each $i$. Realize those three labels simultaneously. The three new apices have distinct colors and differ from the three original vertices by simplicity and area. The four triangles form half the boundary of an octahedron. Replace them by the other half, keeping the four labels, with $s$ on the new middle triangle and $s\oplus i$ opposite color $i$.

The new middle face has the same sign as the old one. At an old middle vertex the two flanking entries summed to zero, while the single new entry is the negative of the old middle entry with its sign reversed. At the new middle vertices the calculation reverses. All sums and face counts are preserved. The old middle degrees fall by two and the three apex degrees rise by two.

Write $c$ for the number of sixes on the old middle triangle and $k$ for the number of fours among the apices. Then $c\le k$, by maximality of the number of fours. If $c=k$ and at least one apex is high, **some old middle degree must be at least ten**. Otherwise the number of sixes gains $3-c$ from eights and $c$ from fours, and loses at most $c+(2-c)$ from the two triples.

### Cutting at a repeated sum

Take a proper even sector at a vertex of degree $n$ with alternating sum zero. Suppose its length is $h$, with $4\le h\le n-4$. The two outer endpoints of the bounding spokes are distinct and of the same color. Cut along the path of these two spokes. Its boundary is a quadrilateral with two copies of the center. Fold the two sides at each copy, merging the two outer endpoints. The first fold leaves a bigon, which the second closes to a sphere. The new degrees at the center are $h,n-h$. The outer degrees $u,v$ become $u+v$. The sector sums satisfy the congruences, the merged sums add, and the area, zero count and integer totals are unchanged.

Equal labels across a new join are impossible. So is a new four still adjacent to a four. Finally the list of counts at degrees $4,6,8$ cannot increase lexicographically when replacing
$$
 (n,u,v)\quad\text{by}\quad (h,n-h,u+v).
$$
For example, splitting ten into four and six with exactly one outer four requires the other outer vertex to be a six. For losses one may count an unspecified high outer vertex as an eight, which only weakens the test. Use all readings attainable by flips. [stars.py](search/crown5/stars.py) implements these comparisons.

### Replacing two or three stars

[disks.py](search/crown5/disks.py) checks explicit replacements for the union of two stars at the ends of an edge or three stars at a face. For a pair we sometimes include the full stars at specified additional marked neighbors. Each witness gives actual readings, a mark at every spoke where needed, and an oriented triangulated replacement disk. No list of all possible fillings is needed.

Here are details justifying the use of **abstract** disks.

1. For two centers use their two common triangles. For three centers use the common face and also the triangle across each of its edges. These are precisely the overlaps of the center fans. Each pair has a unique edge between them and exactly two faces on it. Two distinct faces with the same three vertices would give the whole two-face sphere. Lay out the fans with only the specified identifications, retaining a separate rim position at every other visit. In particular no face is used twice.
2. An actual reading at a center is attainable when it gives the specified lists and marks. At a marked gap the difference rule gives exactly the two simultaneous choices for D and one for E. Each neighboring four is seen once at that center. If two centers have a common neighboring four, they are consecutive in its link because their colors differ and the four's neighbor colors alternate. Thus they share a face at that four. At D the label of that face determines the entire flip. Agreement of the actual readings on their shared faces therefore suffices. This also works when one of the centers is itself a four.
3. In an extension of a pair, an added four already has a run of two or three triangles present. Complete this to four, using the fact that opposite labels differ by its color. The added fours are distinct by the common-neighbor observation and are nonadjacent. Every new triangle belongs to just one added star and does not meet either center. No interior vertex can recur on the final rim. Its full link is already used once in the interior, so such a recurrence would repeat an incident triangle.
4. Thus the sphere is obtained from the abstract disk and its exterior by boundary identifications. A rim vertex or even a rim edge may recur in the sphere. Substitution by a disk homeomorphic relative to the boundary works before any such identification.

For both disks the checker verifies connectedness, the colors and orientation, a single cyclic link at each interior vertex and a single link path at each rim vertex, the boundary order, and Euler characteristic one. It checks zero sums in the interior and equal signed sums **at every rim position**. Hence the vertex congruences and the vector of totals are preserved. Compare area, then zeros, then fours. To bound possible losses of fours on the boundary count every marked rim position whose incident triangle count increases. This overcounts any loss even with repeated positions. If area and zeros tie, a boundary four cannot fall below degree four, by the minimum-area argument. A strict improvement forbids the old readings.

There are 8,833 pair and 2,159 triple witnesses in the first table. A further 52 pairs cover large degrees. The tables are sufficient for the calculation below. They need not exhaust the possible disk changes.

## A sphere with 44 faces

For a different kind of exclusion we use a small sphere with zero integer sums. Here is its complete construction, also in [affine5.py](search/crown5/affine5.py). Use indices modulo six. Write $c_i=1+(i\bmod 3)$. There are four rings $R,B,A,C$ with colors at position $i$ given respectively by $c_i,c_{i-1},c_{i-1},c_{i-2}$.

Make a disk with outer ring $U$ and inner ring $V$, where $(U,V)$ is $(R,B)$ or $(A,C)$. Write $c(v)$ for a vertex color. Choose a parity $p$ and a sign $\epsilon$. The vertex sets, labels and signs are as follows.

| Vertices | Indices | Label | Sign |
|---|---|---:|---|
| $U_i,U_{i+1},V_i$ | all | 0 | $\epsilon$ |
| $U_i,V_{i-1},V_i$ | all | $c(U_i)$ | $-\epsilon$ |
| $V_{i-1},V_i,V_{i+1}$ | $i\not\equiv p\bmod 2$ | $c(V_i)$ | $\epsilon$ |
| $V_p,V_{p+2},V_{p+4}$ | once | 0 | $-\epsilon$ |

Use $\epsilon=+$ on the first disk and $-$ on the second. Join the disks with the following twelve faces.

| Vertices | Label | Sign |
|---|---:|---|
| $R_i,R_{i+1},A_i$ | $c_{i+1}$ | $-$ |
| $A_{i-1},A_i,R_i$ | $c_{i-1}$ | $+$ |

For both independent choices of parity on each side the checker verifies a sphere with 44 triangles, 14 zeros, all vertex sums zero, and the following important fact.

**The 24 vertices have distinct colored affine cosets.** Propagate the midpoint elements and compare the cosets explicitly, with the color part of the comparison. The same argument after cycling colors uses the correspondingly permuted affine generators.

### Matching along a tree

Take a tree on $k$ distinct faces in the dual graph of any of these four models. Match its root at any face in the minimum sphere and follow the tree, always crossing the side with the same two colors. Suppose every visited label agrees with the model. Then
$$
 k\le22,\qquad k=22\ \Longrightarrow\ \text{at least seven matched labels are 0}.
$$

First, the actual faces reached are distinct. The midpoint assignments agree up to common left multiplication all along the tree. Two visits to one actual triangle would give identical cosets for the corresponding model vertices at each color. The 24-coset check forces the same three vertices, hence the same model triangle.

Orient the model with opposite signs on matching faces. Remove the roots and glue their boundaries color for color. We have a sphere. Each identified vertex receives the sum of the two original sums because the removed entries cancel. The totals of the model are zero. Now process the tree in parent-before-child order. Each time two matching triangles share the edge leading to them. Cancel across it, pairing their remaining sides color for color. This makes child pairs adjacent. Previously prescribed adjacencies of surviving triangles remain, since the operation removes just the two faces being processed.

At intermediate steps we allow parallel edges and several spheres. If the vertices opposite a cancellation edge are distinct, this is ordinary cancellation, merging them and adding their sums. If they coincide, the two remaining sides at either end of the edge bound a bigon or already agree. Close each nonempty bigon separately. The sides being identified have equal midpoint elements, by propagation from the common edge through the same label. Hence each resulting sector sum is divisible by 52, even at the vertex that splits. If two sides already agree a degree-two vertex disappears with sum zero. A whole two-face component can also disappear. The totals add over all surviving components, since each removed pair has opposite signs and equal labels.

If the original area was $N$, the remaining area is $N+44-2k$. Some component has nonzero totals so has area at least $N$. This proves $k\le22$. At equality this component accounts for every remaining face. If $j$ zeros were matched there are $14-2j$ more zeros than before, giving $j\ge7$ by maximality.

The advantage is that a match needs **no hypothesis on edges outside the tree**. [match.py](search/crown5/match.py) represents known triangles by nodes with up to three links, indexed by the opposite colors. Include all given fans and the forced fans at their marked fours. Identify known occurrences of the same triangle, propagating the identification across each common known side. Different lists at a forced identification give a contradiction. Starting with a common face one may use either neighborhood to continue a match. The search follows only lists with a fixed label and keeps the first path to each model face. Every successful exclusion therefore gives a tree as above.

## Grouping the small vertices

A **star** records the face lists and the marks in order. Gap $t$ is just before face $t$, starting at 0. Normalize a center to color 1 by cycling colors and nonzero labels together, with the neighbor in gap 0 of color 2. Even gaps then face color 2 and odd gaps color 3. We may reflect in gap 0 and rotate by even amounts. Use the lexicographically least record, comparing lists first. At neighbors use the same sense and color coordinates as at the center, starting at their spoke back to the center.

With $22$ denoting the list $(2,2)$, call a six rectangular when its normalized lists and marks are
$$
 (0,22,33,0,22,33),\qquad (0,0,1,0,0,1).
$$
It has a distinguished plain face 0 in position 0. The two adjacent exterior triangles along its edges there are E faces labeled by the colors **opposite** those edges on the plain triangle. At the other plain face 0 these two labels are interchanged. Thus the distinguished face determines the sense and start unambiguously.

Select a plain triangle of label 0 when it is distinguished at three rectangular corners, or at two rectangular corners with the third high. At it group the rectangular corners together with the E four across each edge **between two of those corners**. This gives respectively three sixes and three fours, or two sixes and one four. Leave all other vertices as singletons, including the high corner. The groups are disjoint. A rectangular vertex has only one distinguished face, and an E four sees the label of its own color exactly once. The selected face would have to be across the edge opposite it there.

### Positions used in a group

Number rectangular corners $C_j$ in cyclic color order, from 0, consecutively before the high corner if present. Write $E_j$ for the four across the edge from $C_j$ to $C_{j+1}$, using indices modulo three and only when both are rectangular. In its own coordinates $E_j$ has lists $(00,33,11,22)$ and no marks. The following pairs are opposite descriptions of internal edges, with gap numbers indicated.
$$
 (C_j,0),(C_{j+1},1)\qquad
 (C_j,5),(E_j,2)\qquad
 (C_{j+1},2),(E_j,3).
$$
The following pairs meet at an outer vertex in consecutive spokes.
$$
 (C_j,4),(E_j,1)\qquad
 (C_{j+1},3),(E_j,0).
$$
Indeed the $11$ at $E_j$ lies between the two rectangular vertices in its own coordinates, and the other two indicated faces follow around that four. Each outer pair thus specifies a **rim corner** of a triangle at the outer vertex. Different such positions give different corners even if the outer vertex repeats. Each is opposite a designated internal edge between a six and a four, on its side away from the other rectangular vertex.

[groups.py](search/crown5/groups.py) uses precisely these positions. If several descriptions of an internal edge have the same numerical code, its actual position still determines which ends to match.

## What the verifier enumerates

Call fours and sixes low. A low vertex record consists of its star, each low neighbor's anchored star, and a blank for each high neighbor. At a four also include the exterior lists across its four rim edges. If both ends of a rim edge are high, the opposite face may be plain or contain a four of the center color. In the latter case its list is repeated or differs by that color. Try all possibilities disjoint from the interior list. A known low end determines that exterior list directly.

The following rules suffice to reproduce the enumeration. The [file guide](search/crown5/README.md) gives the data formats and counts.

* [stars.py](search/crown5/stars.py) enumerates all reduced zero-sum readings through degree ten, marking nonconsecutive gaps in every possible way subject to the four and disjointness rules. A preliminary choice of one reading up to the stated symmetries loses nothing since all markings are tried. The numbers of marked stars at $4,6,8,10$ are $2,58,324,3439$. Cutting at repeated sums leaves $298,2443$ at eight and ten before testing the neighbors.
* [local5.py](search/crown5/local5.py) places adjacent records by their common lists and marks. At consecutive neighbors require agreement on the other face along their shared edge and on whether its apex is a four, whenever known. Apply the disjointness, octahedron and disk tests wherever used. At a pair, the two initial spokes point at one another. At three centers use the sense in which the central face goes around in positive color order. At each vertex start at the spoke to the next color.
* [space.py](search/crown5/space.py) enumerates low vertices and groups. A test at one end of an edge can also use a known face at the other end. At a potential placement of a group match the stars at their specified positions and use the tree test. Every actual low vertex or group has a record in this enumeration. It is harmless to try extra singletons, for example a four that may in fact be grouped.

### A common code for the two ends of an edge

Direct an edge from a color to the next color cyclically. Rotate colors to make this $A=1$ to $B=2$. Call the other vertices of its incident triangles the flanks $L,R$, both of color 3. Record the following data.

1. The stars at $A,B,L,R$ when low and a blank at each high position. Anchor the first two at each other and both flanks toward $A$.
2. The lists $P,Q$ on the two triangles, before and after the spoke at $A$. The corresponding flanks are $L,R$.
3. On a four-high edge also the lists across the two sides opposite the four. At the high center these are the two lists just outside the marked pair. At the four they are part of the exterior data.

Use the same sense for all stars. Reflect the entire description if necessary to put $P<Q$. The lists differ even on a spoke ending at a four. Reading at $B$ instead of $A$ reverses the order of the incident faces, moves the two flank anchors one gap in opposite directions, and requires the corresponding cyclic color change. [The coordinate checks](search/crown5/coordinates.py) reverse the viewpoint for every code.

Number the sorted distinct descriptions by $e$ starting at 1. Keep also a mask $m$ of four bits for $A,B,L,R$ in that order, starting at the least significant bit. A bit is 1 for degree at least ten and 0 otherwise. The **signed code** of a spoke is
$$
 w=\pm(16e+m),
$$
positive at $A$ and negative at $B$. The ends therefore have opposite codes. At any vertex the signs alternate. The tag allows the tie case of the octahedron move to distinguish an eight from a larger vertex.

For a high-high edge we obtain all descriptions directly. A high flank gives a singleton face list, and a low flank provides the face list in its own star between two unmarked gaps to the ends. Use every pair of disjoint lists. Every other description is available from its low end.

### Walks at high vertices

[high.py](search/crown5/high.py) enumerates the possibilities without listing a whole neighborhood for each incident edge simultaneously.

* At degree eight or ten, fix the marked center star. At each gap use as state the previous and current neighbors (anchored low stars or blanks), with their degree bits. A transition advances by one neighbor. The three consecutive neighbors determine the code of the middle spoke. Require the local tests just described, including the degree-ten restriction after splitting. A genuine neighborhood gives a closed walk in one turn, using the layers in order.
* For all degrees from twelve on, read each possible code at a high end with bit 1 in either sense. Remember the parity, previous and current neighbors with their bits, the face list between them, and the adjacent exterior list when either neighbor is a four. This is exactly the information shared between successive descriptions. Advance one gap, recording the code. A real vertex again gives a closed walk. We may include walks that do not give real stars.
* Enumerate all masks for low records, matching designated internal codes at their specified positions. For the rest of this proof the internal edges are exactly the displayed pairs. Call every other edge external. Any external code needs the opposite code at another external position. Iteratively discard rows or transitions failing this test. At eight and ten keep transitions on a closed walk of one turn by comparing reachable start states forwards and backwards. At larger degrees iteratively trim dead ends. No step discards a genuine occurrence, by induction.

This leaves 592,066 cases for the low singletons and groups, 4,525,298 transitions at eight and ten, and 145,124 transitions in the graph for the remaining degrees.

### Additional incompatibility checks

When two records at a common spoke are compared, identify their common faces by color and incident lists. Combine the known stars as in the tree test. At an eight or ten even a partial record with just the indicated neighbors, the flanks and the marked fours suffices for some exclusions. For a grouped vertex the whole group can be used.

[consistency.py](search/crown5/consistency.py) also uses an implication involving three low vertices. At a matched spoke consider either incident triangle. If its third vertex is low, it needs a record with two consecutive spokes matching both other sides of that same triangle. For the choice of side use the smaller or larger list in the coordinates of the respective edge. If no such record exists after already justified exclusions, discard the match. This argument starts with all low records except those already ruled out individually. The verifier checks every suggested exclusion and uses no assumption of completeness for the list of suggestions.

## Curvature accounting

The rest is a finite certificate of two inequalities. Use the integer unit
$$
 Q=13\,000\,000\,000\,000.
$$
A vertex of degree $d$ has budget $(d-6)Q$, possibly negative. A group pools the budgets of its vertices. Assign signed expenses by the rules below. We check that

1. the **sum of all expenses is nonnegative** by checking compatibility across edges, triangles and specified pairs of triangles, and
2. the **expense of every group or singleton is at most its budget** by the star and walk calculation.

Then Euler's formula gives the contradiction
$$
 0\ \le\ \sum\text{expenses}\ \le\ Q\sum_v(\deg v-6)=-12Q.
$$

### Conservation

All unnamed prices are zero. The integer tables are read by [prices.py](search/crown5/prices.py). The [balance check](search/crown5/balance.py) verifies the following claims.

**Edges.** Use only external edges for this rule. The basic price at a positive spoke is `edge` of its code, and at the other end its negative. These cancel. There is an additional price at a low end depending on the low record, the spoke position, and whether it belongs to a group. At a high end it depends on the edge description, with optional overrides specifying a center star and position at degree eight or ten. On a high-high edge this additional price is zero.

Compare the two additional prices for each possible pair of ends with matching unsigned description and opposite signs, even ignoring the tags. Whenever their sum is negative, the verifier requires an incompatibility as proved above. If one uses a grouping to exclude an occurrence it tests every possible such group, including the position of the member in the group. This proves nonnegativity of the sum on every external edge.

**Triangles.** Use all corners, including those on internal edges. Each corner has a negative and a positive spoke. Write its ordered code as $(a,b)$ for spokes $-a,b$. On the same triangle the other two corners necessarily have codes $(b,c),(c,a)$ for some $c$. Charge the table `angle` at each. For any candidate $(a,b)$ with a negative price check that
$$
 \operatorname{angle}(a,b)+\operatorname{angle}(b,c)+
 \operatorname{angle}(c,a)\ge0
$$
for every $c$ with both other corners possible. It suffices to collect all low corners, and at high vertices all corners touching a code from a negative entry. Any negative total would involve a negative entry, and both remaining corners touch it.

**Rims.** Add a nonnegative `rim` price at every corner with a listed code, with specified omissions at low vertices. At each designated rim corner subtract the corresponding price from its group. Its ordered code is known from the two group spokes ending there by reversing their signs. No corner is used twice. Every potentially omitted payment needed by a group is checked impossible by combining that group's view with the recipient's view. The extra payments therefore cover all subtractions.

**Pairs of triangles.** Add a nonnegative `apex` price at low corners. For certain unsigned spoke codes $y$, also charge a signed `band` price at each end of that edge, including internal occurrences. The table uses the signed middle code and the unordered pair of absolute values of the two adjacent spoke codes at that end. For each selected $y$, both endpoints are non-fours and both flanks are fours, as checked directly from the description.

Suppose $y$ occurs between spokes of magnitudes $i,j$, and $-y$ between spokes of magnitudes $u,v$. The two apex corners at the fours have ordered codes $(u,i),(v,j)$ or $(v,i),(u,j)$. Indeed the spoke from the positive end to a flank is negative and the spoke from the negative end to it positive. For both ways to pair them, whenever both corners are possible, check that the two `band` and two `apex` prices sum to at least zero. A corner belongs to just one pair of triangles in this calculation since its opposite edge is unique. Unused apex prices are nonnegative. This proves the last part of conservation.

### Expenses through degree ten

At every low group or singleton add the indicated charges, including any group subtractions. The maximum of expense minus budget is zero, attained 179 times.

At high vertices the expense uses one spoke, two consecutive spokes, or three consecutive spokes. [walk.py](search/crown5/walk.py) expands the state of each walk to remember the preceding spoke whenever a corner price could be nonzero or a selected middle edge follows. Just after a selected edge remember it and its predecessor, so the next transition charges the price of the triple. Selected edges cannot be consecutive because their flanks are fours. All charges are now transition weights. Every genuine closed walk lifts to a closed walk by recording its cyclic history. A high vertex has no apex price or group subtraction.

For degrees eight and ten take any layer as a start. In turn fix each possible starting state, propagate the greatest expense to each state in successive layers by maximum and addition, and read the value at the starting state after one turn. The greatest result minus budget is zero in each degree. Of the 298 and 2,443 stars, 12 and 4 respectively reach equality.

### All larger degrees

The expanded graph for all remaining degrees has 16,516 states and 346,414 transitions. [longwalks.py](search/crown5/longwalks.py) constructs an integer potential $V$ and explicitly checks on every transition from $a$ to $b$ of expense $c$ that
$$
 L(a,b)=10Q-13c+V(b)-V(a)\ \ge\ 0.
$$
On a closed walk the potential differences telescope. Thus the total expense at degree $d$ is at most $10dQ/13$, which is at most $(d-6)Q$ for $d\ge26$. This covers every vertex whose sum might be nonzero.

For $12\le d\le24$ we have the extra condition that the alternating sum of the centered entries is zero. Assign to each transition the signed entry of the face just after its spoke, using the **least centered entry** in that face list and alternating the sign by parity. At a marked gap, an actual pair of entries $(a,b)$ can change to $(-b,-a)$. The change is the same in both entries, so taking the smaller entry in each position preserves the alternating contribution of the pair. Consequently the assigned steps sum to zero at a genuine vertex.

A walk over budget would have
$$
 \sum L < (78-3d)Q.
$$
Start at a minimum of the partial sums of the signed steps. The height is now nonnegative, starts and ends at zero, and changes by at most two at each step. At distance $k$ from either end it is at most $2\min(k,24-k)$, hence at most 24.

The verifier tries every starting state. Here are details of the finite enumeration to specify precisely where minima suffice.

1. In each direction tabulate minimum remaining $L$ to reach height zero in exactly $k$ steps, allowing any ending state. In the reverse direction negate the height changes and keep $L$ unchanged. Use the indicated height range and cap the costs at $42Q$, the largest strict threshold. This gives lower bounds for all genuine completions.
2. From the chosen state at height zero, advance $d/2$ steps separately in the two directions, keeping minimum cost by step number, state and height. Prune only if cost plus the lower bound already reaches the threshold. Join only equal midpoint states and heights whose two minima sum to less than the threshold.
3. Recover **all** qualifying paths by following predecessor transitions backwards, using the saved minima as lower bounds. For the first half reserve the minimum for the other half. For each recovered first half allow the entire remaining budget for the second. Every path below threshold survives, since each partial minimum is bounded above by its actual cost.

For each resulting walk recover the face lists and neighbor stars, rotate to put the spoke to color 2 first, and apply the cutting and pair-disk tests. The counts include any repetitions from different starts.

| Degree | Excluded by cutting | Excluded by a disk | Left |
|---:|---:|---:|---:|
| 12 | 448 | 1,052 | 0 |
| 14 | 6 | 16 | 0 |
| 16 | 14 | 0 | 0 |
| 18, 20, 22, 24 | 0 | 0 | 0 |

This proves the budget bound in every degree. The contradiction to Euler's formula rules out the sphere with nonzero totals. Therefore the proposed power relation cannot hold. This proves the theorem and the infinitude of class 5.
