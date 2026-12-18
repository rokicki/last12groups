# A free product on $b^3$ and $cb^2$ in class 12

**Theorem.** In the group defined by the census entry [aaa abb acbccc](class12proof.md), let $S=b^3$ and $X=cb^2$. The natural map
$$C_2 * \mathbb Z\longrightarrow G,\qquad (s,x)\longmapsto (S,X)$$
is injective. Thus $cb^2$ and $cb^5=XS$ both have infinite order, and $X,SXS$ freely generate a free group of rank two.

An independent integer verifier uses only Python's standard library. The [table](turnweights12.txt) is part of the proof. This result is separate from the Lean check of the original two infinite-order statements.

~~~sh
python3 -B hard/proof/check12short.py
~~~

## Boundary turns

Use the map of [the original proof](class12proof.md) into $H\rtimes C_{24}$ with
$$H=\langle e_i\mid e_i e_{i+1} e_{i+2}e_{i-5},\quad i\in\mathbb Z/24\rangle.$$
At offset $j$ the letter $S$ adds 12, the letter $X$ writes $e_j$ and adds 9, and $X^{-1}$ writes $e_{j-9}^{-1}$ and subtracts 9. In particular $S$ has order two.

Expand a nonempty reduced free product word by splitting powers of $X$ into single letters. A word with no $X^{\pm1}$ is detected by the offset. Otherwise the resulting word on the $e_i$ is freely reduced. At a change of sign the intervening $S$ is mandatory and changes the index by 12. For two positive letters the index change is 9 or 21 according as $S$ is absent or present. For two negative letters it is $-9$ or $-21$.

If the result in $H$ were trivial, choose a shortest nonempty contiguous interval representing the identity. Take a least-area planar filling of this interval. Its $n$-letter boundary is simple by [the shortest interval argument](turns12.md). All turns except the closing one retain the prescribed index changes. Suppress degree-two vertices between ordinary faces and retain every boundary vertex. Write $v,e,f$ for the numbers of vertices, arcs and ordinary faces. Then $v-e+f=1$ and the total ordinary perimeter is $2e-n$.

## Weights and budgets

Use the same ordinary tags as the original proof. The square has cyclic tags $0,1,2,3$ on its four original edges. One triangle has tags $4,5,6$ on positions $0,12,3$. The other has tags $7,8,9$ on positions $01,2,3$. Here $12$ and $01$ denote double arcs. Tag 10 is used at every exterior side. Give a neighboring face color 0 for the square, 1 or 2 for the respective triangles, and 3 for the exterior.

A side $i$ is opposite $j$. In positive face order let $a,l$ be the mates of the preceding and following sides on the face of $i$. Give $i$ the signed budget in the row
~~~text
y i j a l budget
~~~
of the table. An exterior side has constant budget 15. For an ordinary $k$-gon every choice of compatible mates yields a budget sum at most $30(k-2)$.

Use $t=0$ for an initial endpoint I and $t=1$ for a terminal endpoint T, in the direction of the positive labels. On each of the two faces of an arc, record the mate of the other incident side at that endpoint, say $a,b$ respectively. Also record the colors $u,w$ of the neighbors across the remaining side on each incident triangle. For an incident square or exterior use $-1$ in place of that color. The other side on the exterior is always recorded as 10. Sort the two face records by their tag $i<j$, carrying their data with them. The weight of the endpoint is the nonnegative entry in
~~~text
z t i j a b u w weight
~~~
of the table. The first line of the table is the scale 30 and the correction $-6$ used below.

For any arc the two endpoint weights sum to at most its two side budgets. Hence the sum $W$ of all endpoint weights satisfies
$$W\le 30(2e-n-2f)+15n=60(v-1)-15n.$$

## Integer checks at the vertices

At an interior vertex all ordinary faces alternate in sign, giving even degree at least four. The weight is at least 60. At a boundary vertex traverse the ordinary corners from the preceding boundary letter to the next. Here are the checked minima for the prescribed index changes.

| Incoming and outgoing signs | First and last crossings | Change modulo 24 | Minimum |
|---|---|---|---:|
| $+,+$ | T I | 9, 21 | 45 |
| $-,-$ | I T | 15, 3 | 45 |
| $-,+$ | I I | 12 | 39 |
| $+,-$ | T T | 12 | 51 |

To reproduce the checks, [check12short.py](check12short.py) generates complete face assignments before collecting possible side and corner records. A corner has an arrival side, a departure side, the two opposite tags, the triangle's remaining color if applicable, and an arrival endpoint type. A T arrival follows positive face order, adding the difference between the first index of the next arc and the last index of the arrival arc. An I arrival follows reverse order and uses the opposite difference. The offsets of the original four positions are $0,1,2,-5$. Join matching departures and arrivals with their endpoint costs.

* For interior vertices, search for a return to the starting record and residue zero at cost below 60. Start with a T arrival and retain the length capped at four to forbid shorter returns. The program checks all 292 eligible starting records. There are no such returns.
* For boundary vertices, compute the least cost from the first crossing on the exterior through ordinary corners to the first return to the exterior. The accumulated residue must equal the index change of the two boundary letters. The search also includes degree-two returns.
* These shortest-path checks use integer weights with no length cutoff for a potentially cheap walk. They are finite even when a weight vanishes. There are 2,436 face checks and 20,083 checks of paired sides. All 4,792 table entries are used.

Define a correction of $-6$ at I I, $+6$ at T T, and zero otherwise. The corrections around the boundary sum to zero since every exterior edge has one end of each kind. After **subtracting** the correction, the $n-1$ prescribed turns each cost at least 45. The closing turn has adjusted cost at least $-6$ by nonnegativity alone. Consequently
$$W\ge 60(v-n)+45(n-1)-6=60v-15n-51.$$
This exceeds the upper bound by nine. Thus no reduced word as above can be the identity. The statement about $X,SXS$ follows by expanding any reduced alternating product of their nonzero powers.
