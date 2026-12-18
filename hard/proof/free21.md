# Four free generators in class 21

Use the notation of [the four-pentagon proof](class21.md). In the census presentation
$$G=\langle a,b\mid a^4,\ abab a^{-1} b^{-3}\rangle$$
put $e_i=a^i b a^{-(i+1)}$, with indices modulo four. These are exactly the four edge loops after contracting the filled $a$-circuit.

**Theorem.** The four elements $e_0^{211},e_1^{211},e_2^{211},e_3^{211}$ freely generate a subgroup of $G$.

Here is the finite part of the proof, runnable from the workspace root.

~~~sh
python3 -B hard/proof/check21free.py
~~~

It uses [the interior table](search/nonnegative21.txt) and [a supplement](free21.txt). Every comparison in [the checker](check21free.py) is integral.

## 1. Cut out bridges first

A block means a maximal power of a single $e_i$ in a cyclically reduced word. For a word consisting of one power use one block. A reduced relation among the proposed generators could be cyclically reduced in those generators, then expanded to a nonempty cyclically reduced null word with every block of length at least 211.

Allow **one** exceptional block of arbitrary positive length. Among nonempty cyclically reduced null words satisfying this weaker condition, choose one with the fewest blocks $k$, then take a least-area planar filling. The case $k=1$ is impossible by [section 8](class21.md#8-direct-boundary-proof-for-ba-1), or by the same cyclic exterior check below. All four indices are equivalent by conjugation.

No two sides of the exterior can pair across the same edge. Such an edge would be a bridge, with the exterior reading
$$e_i^\epsilon\, U\, e_i^{-\epsilon}\, V$$
cyclically. Both $U$ and $V$ would be null words, since each is a path from a vertex back to itself. The two displayed letters lie in distinct blocks of the same generator, so on each side there is at least one whole intervening block. Choose the side which contains no short block among its whole intervening blocks.

Cyclically reduce this side. It was nonempty and freely reduced, so its cyclic reduction is still nonempty. The two end fragments of the cut blocks use the same generator. They either combine into one possibly short block or cancel completely, leaving a sequence of whole long blocks. Cyclic reduction of that sequence can again remove pairs of end blocks and create at most one possibly short block where it stops. There are strictly fewer than $k$ blocks. This contradicts the choice of the word.

## 2. Treat a block junction as an exceptional vertex

Put the exterior into the diagram as an extra face of the sphere. Let its length be $n$. No ordinary pair folds by minimality of area. There are no degree-one vertices because all words are cyclically reduced. No ordinary face contains consecutive equal signed letters. Hence every degree-two vertex incident to the exterior occurs at a block junction.

Suppress degree-two vertices **only between ordinary faces**. The three ordinary shapes from [section 2](class21.md#2-the-three-shapes) still suffice. Every exterior arc is a single edge. Call a vertex exceptional if any occurrence of a block junction is there. At most $k$ vertices are exceptional, even when the boundary visits a vertex several times. All other vertices have degree at least three.

Use the tag $t=13$ on a positive exterior arc, and $m=\bar t=-14$ on a negative one. Its two end tags are both the tag of that arc. Within a block the two descriptions of a corner agree. The turn there is $-1$ at $t$ and $+1$ at $m$. At a junction keep the two descriptions separate. Exterior tags can match ordinary single arcs of the opposite sign only.

## 3. Weights and the cost of a junction

The conventions for $V,F,L,R,N$ are in [sections 3 and 4](class21.md#3-local-weights). Take $D=660$. Multiply the interior table by 11. On ordinary faces use the same allocation formula, taking the neighboring exterior tag from the particular arc across which one looks.

On an exterior block of length $s$ and tag $i$, let $l_1,\ldots,l_s\in L(i)$ be the ordinary neighboring tags across its successive arcs. Choose any $l_0,l_{s+1}\in L(i)$. The allocation on arc $u$ of that block is
$$F(l_{u-1},l_u,i,N(l_{u+1})).$$
The table includes a potential $P_t$ on pairs. Set
$$P_m(x,y)=-P_t(\overline{N(y)},\overline{N(x)}).$$
For both signs the checker verifies
$$F(x,y,i,N(z))\le 649 + P_i(y,z)-P_i(x,y),\qquad
\max P_i-\min P_i\le 501.$$
The sum over that block is at most $649s+501$. On a single cyclic block the potential would telescope completely.

At every ordinary, nonexceptional vertex use the usual endpoint charges. The sum is at least $2D$, including at vertices with several exterior corners. Set **all** charges at each exceptional vertex to zero.

To see that the arc inequality still holds, consider
$$V(a,l,i,b)+V(c,j,r,d)\le F(c,l,i,b)+F(a,j,r,d),\qquad j=P(i),\quad r=N(l),$$
where $P(i)$ here means the previous tag. The two central tags at either endpoint are determined by the sides of the arc itself. At a nonexceptional endpoint the two outer tags are the actual ones in cyclic order. At an exceptional endpoint take the two outer tags from the two allocations independently. For example at the first endpoint the first allocation specifies $b\in R(i)$ and the second specifies $a\in L(l)$. This is allowed because all combinations were tested. Dummy neighbors at the ends of a block only affect such an endpoint. The tested charge at that endpoint is nonnegative, so replacing it by zero is valid. This is why no compatibility between the two exterior tags at a junction is needed.

The check covers 1,331 exterior triples per sign, 1,122,028 arc configurations, 181,440 ordinary face configurations and 1,964 starting vertex triples. The minimum return cost is 1,320.

## 4. Euler's formula

Write $v,e,f$ for the counts after suppression, where $f$ counts ordinary faces only. Then $v-e+f=1$. The total ordinary perimeter is $2e-n$, so
$$2D(v-k)\le D(2e-n-2f)+649n+501k.$$
Equivalently,
$$11n\le 1821k-1320.$$
On the other hand $n\ge 211(k-1)+1$, so $11n\ge 2321k-2310$. The lower bound exceeds the upper bound by $500k-990>0$ for $k\ge 2$. This contradiction proves the theorem. The exponent 211 is a sufficient bound.

There is also a free product description. The subgroup generated by $a$ and $Y=(ba^{-1})^{211}$ is $C_4 * \mathbb Z$ on those generators. In a free product normal form, move powers of $a$ to the right. Consecutive nonzero powers of $Y$ are changed into powers of distinct successive conjugates by $a$. They give a reduced word in the four free generators. A final power of $a$ is detected modulo four.
