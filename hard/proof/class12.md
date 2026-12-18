# Class 12 is infinite

**Claim.** The group with census presentation `aaa abb acbccc` is infinite. In fact, a subgroup of index 24 has an aspherical finite square complex of Euler characteristic 4.

The key step is to suppress the vertices of degree two in a reduced spherical diagram **before** assigning weights. Each edge now carries two numbers, one at each endpoint. They depend on the two faces meeting along the edge.

## A small complex

Eliminating $a=b^{-2}$ and rotating the last relator gives

$$G=\langle b,c\mid b^6,\ c^3 b^{-2} c b\rangle.$$

Use the epimorphism to $\mathbb Z/24$ with $b\mapsto4$, $c\mapsto1$. In the corresponding cover of the presentation complex the $b$-edges form four hexagons. Each has six discs attached along the same circuit. Retain one disc per hexagon and collapse each filled hexagon to a vertex. Removing the duplicate discs preserves the fundamental group, and the collapses are homotopy equivalences.

The resulting complex $X$ has four vertices indexed modulo 4, and 24 directed edges $e_i$ from $i$ to $i+1$ modulo 4, with edge indices taken modulo 24. Its 24 square faces, read positively, have boundaries

$$F_t=e_t\ e_{t+1}\ e_{t+2}\ e_{t-5}.$$

Thus $\pi_1X$ is the kernel of the epimorphism and $\chi(X)=4$. It suffices to exclude a nonempty reduced spherical diagram over $X$. Indeed, diagrammatic reducibility implies $\pi_2X=0$ for a two-complex. If the kernel had finite order $h$, the universal cover would be a finite simply connected two-complex with $H_2=0$ by Hurewicz, giving $1=\chi(\widetilde X)=4h$.

## Three possible face shapes

Suppose a reduced spherical diagram exists. Each face is positive or negative according as its boundary follows or opposes the directed edges. Adjacent faces have opposite signs, so all vertex degrees are even. For comparisons, always list the edges of both faces in the positive direction.

Number the positions of a face $0,1,2,3$. Equal positions across a shared edge force equal starts $t$ and a folding pair, excluded by reduction. The successive differences in edge index around a positive face are $1,1,-7,5$ modulo 24. Thus two faces sharing a run of two edges must match positions $01$ against $12$. A run of three would force a fold. Each degree-two vertex lies inside such a common run, and at most one corner of each square can be suppressed since the two possible runs overlap. This also rules out a diagram consisting only of degree-two vertices.

Suppress all degree-two vertices. An arc is one edge or the resulting double edge. Vertex degrees are now even and at least four. There are just three possible shapes. An arc ID names its shape and position, and the budget is a number assigned to each occurrence of that arc in that face.

| Shape | Arc IDs in positive order | Original positions | Budgets |
|---|---|---|---|
| Square | 0, 1, 2, 3 | 0, 1, 2, 3 | 3, 3, 1, 5 |
| Triangle | 4, 5, 6 | 0, 12, 3 | 1, 4, 1 |
| Triangle | 7, 8, 9 | 01, 2, 3 | 0, 1, 5 |

## A curvature certificate

In the symmetric table below, row $i$ and column $j$ identify the two sides of one arc. The first digit is the weight at its initial endpoint and the second at its terminal endpoint, always in the positive edge direction. A dash pair means the matching is impossible by length or by reduction. Every possible matching is covered.

```text
     0  1  2  3  4  5  6  7  8  9
 0  -- 15 11 33 -- -- 13 -- 11 35
 1  15 -- 11 33 11 -- 13 -- 11 35
 2  11 11 -- 33 11 -- 11 -- -- 33
 3  33 33 33 -- 51 -- -- -- 33 --
 4  -- 11 11 51 -- -- 11 -- 11 51
 5  -- -- -- -- -- -- -- 13 -- --
 6  13 13 11 -- 11 -- -- -- 11 --
 7  -- -- -- -- -- 13 -- -- -- --
 8  11 11 -- 33 11 -- 11 -- -- 33
 9  35 35 33 -- 51 -- -- -- 33 --
```

The two digits sum to at most the combined budgets of the two sides. Each $k$-gon has total budget $6(k-2)$. Consequently the total endpoint weight is at most $12(E-F)$ where $E,F$ count arcs and faces.

**Every vertex has weight at least 12.** All digits are positive, so only degrees 4, 6, 8 and 10 need checking. Here is the complete finite check in recurrence form.

Let $N(i)$ be the next arc in the same face and let $d_i$ be the exponent of $b$ following the last edge of arc $i$ in the original relator. In ID order,

$$d=(0,0,-2,1,0,-2,1,0,-2,1).$$

At the corner after arc $i$ the edge index changes by $1+4d_i$ in the positive direction. Take the cyclic order at a vertex that crosses a terminal end from a positive face to a negative one. A pair of successive crossings goes from positive corner $i$ across terminal ends $(i,j)$ to negative corner $j$, then across initial ends $(N(j),N(k))$ to positive corner $k$. Both table entries must exist. Its cost and residue change are

$$T_{ij}+S_{N(j),N(k)},\qquad d_i-d_j\pmod 6,$$

where $S,T$ are the first and second digits. Closing the walk forces total residue zero, since the edge indices return modulo 24. This check allows all such walks, including any that might fail a further global compatibility condition.

For each starting $i$, start at cost zero in state $(i,0)$. Repeat the two-crossing step above, retaining the least cost for each (current corner, residue) pair. The least costs of returning to the initial state, minimized over starts, are

| Degree | 4 | 6 | 8 | 10 |
|---|---|---|---|---|
| Minimum | 12 | 12 | 12 | 14 |

[check12.py](check12.py) checks the possible runs, table, budgets and recurrence with integers. Run `python3 hard/proof/check12.py` from the workspace root. No solver, packages, quotient files or floating-point computations are needed.

Summing at vertices now gives $12V\le 12(E-F)$, contradicting $V-E+F=2$. This proves the claim.

## Relation to the literature

This is the $\{3,1\}$ entry of $(K_6^-)$ in [Bogley, Edjvet and Williams, Table 1](https://arxiv.org/pdf/1809.03460#page=24). The ordinary diagrammatic reducibility implication used above is recalled immediately before their Theorem 3.4. The relative cellular model is also aspherical. Replace the $b$-presentation complex by a $K(C_6,1)$ before taking the cover. Its preimage has four contractible components since $b$ maps to an element of order six. Collapsing them gives precisely $X$. Thus the cover, and hence the relative cellular model, is aspherical. The base group embeds by the map to $C_{24}$.
