# Counting turns on a simple boundary in class 12

Use the generators of [the census presentation](class12proof.md).

**Theorem.** For every $m\ge2$ put $S=b^3$ and $Y_m=(cb^3)^m b^2$. Then
$$\langle S,Y_m\rangle \cong C_2 * \mathbb Z$$
on the indicated generators. For example $cb^3 c b^{-1}$ and its conjugate by $b^3$ freely generate a free group of rank two.

The [one-letter version](short12.md) now follows with another table, since $Y_1=cb^5$ and $Y_1 S=cb^2$.

The same argument gives a shorter proof for the [free product with $C_6$](free12.md). The only new check uses the indices of the two exterior letters at a vertex.

~~~sh
python3 -B hard/proof/check12turns.py
~~~

## A simple exterior

Work in
$$H=\langle e_i\mid e_i e_{i+1}e_{i+2}e_{i-5},\ i\in\mathbb Z/24\rangle.$$
Suppose a nonempty freely reduced word on the $e_i$ is trivial. Take a **shortest nonempty contiguous interval** $U$ of that word which is trivial. Write $n=|U|$. No generator is trivial, as they can all be sent to $1\in\mathbb Z/4$. In particular $n\ge2$. Its first and last letters cannot be inverses, by minimality and free reduction.

A least-area diagram for $U$ has a simple boundary. Two visits to a vertex other than the prescribed identification of start and end would give a nonempty shorter interval trivial in $H$. Indeed one can label the vertices by the group elements represented by paths from the start. This rules out every bridge on the exterior, since the boundary is cyclically reduced. A benefit of taking a linear interval is that only the turn where it closes may lose its prescribed form.

As in [the proof with eleven tags](class12proof.md), suppress the degree-two vertices between ordinary faces. Keep **all** boundary vertices, including any degree-two vertex. Interior vertices are now even of degree at least four. The three ordinary shapes are the same, since no ordinary faces fold and no three successive edges can match. Use the [free product table](free12.md) with exterior price 5. If $v,e,f$ count vertices, arcs and ordinary faces, the total endpoint weight satisfies
$$W\le 6(2e-n-2f)+5n=12(v-1)-n.$$
Every interior vertex has weight at least 12.

## An open walk at each exterior vertex

Read the boundary word from the incoming letter to the outgoing letter. The index change $d$ is the index on the outgoing letter minus the index on the incoming letter, independent of signs. Write I for an initial endpoint and T for a terminal endpoint in positive label direction. Set
$$\theta(\mathrm{I},\mathrm{I})=1,\qquad
\theta(\mathrm{T},\mathrm{T})=-1,\qquad
\theta(\mathrm{I},\mathrm{T})=\theta(\mathrm{T},\mathrm{I})=0.$$
The sum of $\theta$ around the boundary is zero since each letter supplies one endpoint of each kind.

At a boundary vertex walk through the ordinary corners, crossing the incoming boundary edge first and the outgoing one last. Each ordinary corner entered through T adds its ordinary index change $D_j$ to the running residue. One entered through I adds $-D_j$. The crossings alternate between T and I. The last crossing must occur at residue $d$.

Here are the lower bounds for **weight minus $\theta$**. All changes are modulo 24.

| Incoming and outgoing signs | Endpoints | Cost at least 12 | Cost at least 10 | Any change |
|---|---|---|---|---|
| $+,+$ | T I | 13 | 9 or 21 | 8 |
| $-,-$ | I T | 11 | 15 or 3 | 8 |
| $-,+$ | I I | | 12 | 8 |
| $+,-$ | T T | | 12 | 8 |

In the two middle columns the entries are the permitted changes. The [integer checker](check12turns.py) uses shortest paths on triples of corner tag, residue modulo 24 and next crossing type. Each crossing has positive cost. The exterior is used only at the endpoints. This includes walks with just one ordinary corner.

## The blocks

Use the map into $H\rtimes C_{24}$ of [the main proof](class12proof.md), where $b$ adds 4 to the offset and $c$ writes the current indexed letter before adding 1. The involution $S$ adds 12. A positive $Y_m$ beginning at offset $j$ writes
$$e_j e_{j+13}\cdots e_{j+13(m-1)}$$
and adds $13m+8$ to the offset. A negative block first subtracts the whole offset change and writes the inverse of the corresponding positive word.

Take a nontrivial reduced free product word. A pure $S$ is already detected. Split every power of $Y_m$ into blocks of exponent $+1$ or $-1$. Between consecutive blocks there can be either zero or one $S$, with one required at a change of sign. At a positive-to-positive junction the index change is $13+8$ or $13+8+12$. The negative-to-negative changes are their negatives. At a change of sign the index change is 12. In particular the resulting nonempty word in $H$ is freely reduced.

If it were trivial, take $U$ as above. Among its $n-1$ linear turns, let $j$ occur at block junctions. They are spaced at least two letters apart, so $j\le\lfloor n/2\rfloor$. Every other linear turn is internal to a block. Give the closing turn the unrestricted bound. Adding all contributions gives
$$12v-2j-4\le W\le12(v-1)-n.$$
This forces $2j\ge n+8$, a contradiction. This proves the theorem. The free basis assertion follows by grouping powers of consecutive equal conjugates in the free product.

## Longer blocks with arbitrary junctions

In the proof for $\langle b,(cb^3)^4\rangle$ there are at least four letters per block. Between opposite signs a nontrivial intervening $b^d$ gives nonzero index change $4d$. This again gives a freely reduced word. Now the junctions can be arbitrary, with $j\le\lceil(n-1)/4\rceil$. Hence
$$12v-4j-4\le W\le12(v-1)-n,$$
which is impossible since $4j\le n+2$. The same proof even allows one shorter block. In that case $j\le\lceil(n-1)/4\rceil+1$, so $4j\le n+6$ still suffices.
