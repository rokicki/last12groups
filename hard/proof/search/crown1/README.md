# Checking class 1

Read [the proof](../../infinite1.md) for the geometric argument and the [Lean guide](../../../../lean/triangles.md) for a separate formalization of the full proof. From the repository root run

~~~sh
python3 -B hard/proof/search/crown1/verify.py
~~~

The verifier is local. It uses integer arithmetic, the Python standard library and [prices.txt](prices.txt). Run the script with assertions enabled. A full check takes about 12 seconds on the development laptop. There are no solver dependencies.

## What to expect

| Test | Result |
|---|---|
| [Powers](powers.py) | Orders 12 and 38, pairwise trivial intersections |
| [Three disks](moves.py) | Costs $(4,13)$ to $(4,11)$, $(4,12)$ to $(2,12)$ and $(5,12)$ to $(3,12)$ |
| [Stars](stars.py) and [expenses](small.py) | Maxima 0, 2 and 4 at degrees 6, 8 and 10 |
| [Long walks](large.py) | 748 states, 28,716 arcs, 42 possible starting states up to reversal |
| [Receipts](receipts.py) | 54,133 plain cases, 109,283 fours, minimum numerators 600,000,000 and 600,000,067 at the two patches |

The final line should be `Class 1 integer certificate verified`. The counts are useful cross-checks. The inequalities tested in the loops supply the proof.

## The integer keys

The first line of the file gives a denominator $Q$. The remaining 45,061 lines each give a signed numerator and a tuple. [charges.py](charges.py) uses `ast.literal_eval` to read each tuple, rejects duplicate keys and checks the absolute or one-sided bounds used for the exceptional vertices.

The following conventions specify every key. Nonzero labels and vertex colors are cycled together. A vertex's own coordinates put its color at 1. A list is a tuple of one or two labels in sorted order. In a star $(P,M)$, $P$ is the tuple of lists, and $M$ the tuple of mark bits. Gap $t$ precedes face $t$, with indices from 0 read cyclically. Anchoring at a gap makes it gap 0. Reflection at the anchor reverses $P$ and reverses the order of the marks other than the initial one.

The high tags are $0,-1,-3$ as in the proof. When viewed across a gap, a six or four is represented by its full star anchored back toward the observer. This uses the same sense around both vertices. The first face at the neighbor therefore matches the face preceding the observer's gap. To re-anchor that neighbor toward the preceding neighbor, advance one gap at the neighbor. For the following neighbor, go back one gap.

For compact integer encodings start with 1 and append one base-32 digit per list. The digits are $a+1$ for $(a)$, and $6+5a+b$ for $(a,b)$.

### Plain face, 28,559 keys

A key has form `('q',s,F,A,B,C)`. Use the paying vertex as color 1 and let $R_i$ be the list across the side opposite color $i$. The label is $s$ and the next three entries are $R_1,R_2,R_3$, except that $F$ is the empty tuple if neither of the other vertices is a six. In that case the payer cannot generally see $R_1$.

The triple $C$ gives the types of the three corners in color order. For each six separately, normalize its color to 1 and read the central triangle from its neighbor of color 2 to its neighbor of color 3. Number that face 0. Encode the lists of faces 2,3,4 by the base-32 rule. In particular the code of $(33,0,22)$, with double digits indicating repeated lists, is 57394. The two remaining lists next to the central face are already specified by its exterior data. A high corner uses its high tag.

### Direct payment, 1,164 S and 10,214 H keys

A key has form `('S',j,1,G,L,R)` or `('H',j,t,G,L,R)`. Use the receiving four as color 1 and its gap pointing to the payer of color $j$ as gap 0. For S the payer is a six. Take $G$ to be its star anchored toward the four. For H the payer is high with tag $t$. Use the four's star as $G$.

For the preceding and following neighbors around the four, specify the high tag or the whole six-star anchored toward the four. For a six the integer is the code of its six lists plus $32^7\sum_{i=0}^5 M_i2^i$. Here all stars use the frame of the four. For S these two numbers are $L,R$. For H pair each number with the exterior list on the corresponding rim edge of the four. These data are unchanged in meaning if viewed from the payer. In that view the following neighbor around the four precedes the pair at the payer, and the preceding neighbor follows it.

Form the tuple $(G,L,R)$ also in reverse by reflecting each star before encoding it, and exchanging the two flanks. Keep the lexicographically lesser tuple.

### Rim sector, 4,750 keys

A key has form `('X',U,V)`. Use the direction of decreasing cyclic colors on the rim. Read the three faces in the sense going from the incoming rim edge to the outgoing edge. The records $U,V$ are respectively the incoming and outgoing edges.

For an edge from $i+1$ to $i$ the record is a four-tuple.

1. Exterior list in coordinates of color $i$.
2. One if the patch face at this edge sees a four, zero if it sees an interior six.
3. Type of the endpoint of color $i+1$.
4. Type of the endpoint of color $i$.

Each type is its high tag or the full six-star **in its own colors** anchored to the other endpoint, reading around both vertices in the specified sense. This convention makes the outgoing record of one rim position the incoming record of the next. For the open patch the end records come from an E of color 1 with the edge directed from 3 to 2. In the E frame the anchors toward the four at vertices 3 and 2 move by $+1$ and $-1$, respectively, to face one another. This is the formula in `check_fours`.

### Long graph potential, 374 keys

A key has form `('N',V)`. For a center of color 1 the unmarked gap record $V=(p,A,B,(g,t))$ consists of the other color minus two, the preceding and following lists, and a neighbor. At a high neighbor $g$ is empty and $t$ is the high tag. At a six $g$ is its star in the center's coordinates anchored to the center, and $t=1$. Interchanging $A,B$ and reflecting $g$ reverses the state. The table stores the potential for the lexicographically smaller member of each pair. Negate it for the other member. The long graph tests the potential on every arc and independently computes the needed bounds on the shorter closed walks.

## Scope

The certificate establishes local inequalities for use in the proof. The argument passing from presentations to diagrams, the minimality argument, the interpretation of the patches and the final Euler count are mathematical arguments in the accompanying text. This is a computer-assisted proof.
