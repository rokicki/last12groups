# Class 12 is infinite

**Claim.** In the census generators of `aaa abb acbccc`, both $cb^2$ and $cb^3$ have infinite order.

The [shorter free product witnesses](short12.md) are $b^3$ and $cb^2$, which generate $C_2 * \mathbb Z$. In particular $cb^5$ has infinite order too.

A [stronger result](free12.md) uses a different exterior row to show that $b$ and $(cb^3)^4$ generate the free product $C_6 * \mathbb Z$. The Lean proof below covers the original two infinite-order claims.

The exact presentation is [census entry 27477](../../results/class12.txt#L27477),
$$\langle a,b,c \mid a^3=1,\ ab^2=1,\ acbc^3=1\rangle.$$
The line `12 AAA ABBBBABBBaB` in [hard/open.txt](../open.txt) uses two generators.
Write $u,v$ for its lowercase generators. Following the handover convention, the capital letters denote $A=u^{-1}$ and $B=v^{-1}$. Identify $u=a$ and $v=c$ in the census.
Then $acbc^3=1$ gives $b=BAB^3$, and $ab^2$ becomes $A^{-1}BAB^4AB^3$.
Rotating gives $AB^4AB^3A^{-1}B$, exactly the listed word.
The witnesses in these letters are $B^{-1}A$ and $B^{-1}ABAB^3$.

The two permutations named `a,b` in `hard/perm/perm_12p2.g` are $u,v$ respectively. In GAP multiplication order the census triple is $(u,v^{-1}u^{-1}v^{-3},v)$.
The proof below uses only the census relators.

The proof has one small computational step. It is an integer check on eleven arc types. Run `python3 hard/proof/check12power.py` from this directory to check both witnesses. The check uses only the Python standard library.

## 1. Replace the group by a convenient image

Eliminating $a=b^{-2}$ and rotating the final relator gives
$$G=\langle b,c\mid b^6,\ c^3 b^{-2}c b\rangle.$$

Take indices modulo 24 and put
$$H=\langle e_i\ (i\in\mathbb Z/24)\mid
  R_i=e_i e_{i+1}e_{i+2}e_{i-5}\ (i\in\mathbb Z/24)\rangle.$$
Shifting every index by one permutes the relators. In $H\rtimes C_{24}$ let $t$ generate the cyclic factor, with $t e_i t^{-1}=e_{i+1}$. Send $b$ to $t^4$ and $c$ to $e_0t$. These satisfy both relations since the second evaluates to $R_0$.

For $q=2$ or $3$ put $h=1+4q$, respectively 9 or 13. If $(cb^q)^n=1$ for some $n>0$, then $nh=0\pmod{24}$ and
$$W=e_0 e_h e_{2h}\cdots e_{(n-1)h}=1\quad\text{in }H.$$
The step between consecutive indices of $W$, including the wrap, is always $h$.

## 2. The hypothetical diagram

Take a least-area van Kampen diagram for $W$. Regard its exterior as one additional face on the sphere, read with the opposite orientation. Equivalently, take a planar map with one distinguished face and all other faces labelled by cyclic shifts of $R_i^{\pm1}$. The distinguished boundary is entirely positive in one direction, so there is no edge paired to another part of that boundary. Interior faces cannot fold across an edge by minimality.

Every face is positive or negative. Neighbors have opposite signs, and the degree at each vertex is even. Label positions on every ordinary face $0,1,2,3$ in the **positive** direction, also for a negatively oriented face. Matching the same position across an edge would force the same $R_i$ on both sides and give a fold.

The successive changes of index on an ordinary face are $1,1,-7,5$ modulo 24. Thus a common run of two edges can only match positions $01$ against $12$. No common run of three edges is possible. Neither 9 nor 13 occurs as a change, so the exterior cannot share a two-edge run through a degree-two vertex.

Suppress all degree-two vertices. There is at most one on each ordinary face because the two possible runs overlap. This gives a map with degrees at least four and the same Euler characteristic. Its edges, called arcs below, each contain one or two old edges. Write $V,E,F$ for its numbers of vertices, arcs and faces, **including the exterior**.

## 3. The weights

These are all the face shapes and the budget for each side. The notation $12$ or $01$ in the positions column denotes a two-edge arc.

| Face | Arc IDs in positive order | Original positions | Budgets |
|---|---|---|---|
| Square | 0, 1, 2, 3 | 0, 1, 2, 3 | 3, 3, 1, 5 |
| Triangle | 4, 5, 6 | 0, 12, 3 | 1, 4, 1 |
| Triangle | 7, 8, 9 | 01, 2, 3 | 0, 1, 5 |
| Exterior | 10 on every side | one letter | 6 per side |

For an arc with IDs $i,j$ on its two sides, assign the first digit of the entry below to its **initial** endpoint and the second to its **terminal** endpoint, in the direction of the positive edge labels. The table is symmetric. A dash pair excludes a fold, unequal lengths or a pairing of the exterior with itself.

```text
      0  1  2  3  4  5  6  7  8  9
 0   -- 15 11 33 -- -- 13 -- 11 35
 1   15 -- 11 33 11 -- 13 -- 11 35
 2   11 11 -- 33 11 -- 11 -- -- 33
 3   33 33 33 -- 51 -- -- -- 33 --
 4   -- 11 11 51 -- -- 11 -- 11 51
 5   -- -- -- -- -- -- -- 13 -- --
 6   13 13 11 -- 11 -- -- -- 11 --
 7   -- -- -- -- -- 13 -- -- -- --
 8   11 11 -- 33 11 -- 11 -- -- 33
 9   35 35 33 -- 51 -- -- -- 33 --
```

Append one of these rows as row 10, its transpose as column 10, and use `--` at $(10,10)$.

```text
q=2  63 53 51 72 61 -- 52 -- 51 74
q=3  36 16 15 47 34 -- 16 -- 25 45
```

For each allowed pairing, the sum of its digits is at most the sum of the two side budgets. Each ordinary $k$-gon has budget $6(k-2)$ and the exterior has budget $6n$. The total weight therefore satisfies
$$\text{weight}\le 12(E-F)+12.$$

## 4. Why each vertex costs at least 12

All digits are positive, so it remains to check degrees 4, 6, 8 and 10. Label a corner by the arc $i$ preceding it in positive face order. Write $N(i)$ for the next arc in that order, with $N(10)=10$. The change from the last edge of $i$ to the first edge of $N(i)$ is
$$D=(1,1,-7,5,1,-7,5,1,-7,5,h)\pmod{24}.$$

Walk around the vertex, starting at a positive corner and crossing its incoming arc first. From positive corner $i$ cross a terminal endpoint to negative corner $j$, then cross an initial endpoint to positive corner $k$. The weight of the pair of crossings is the second digit at $(i,j)$ plus the first digit at $(N(j),N(k))$. The change of edge index is $-D_i+D_j$. Both table entries must be allowed. A complete walk must return to its starting corner type and to residue zero modulo 24.

For each starting type, initialize cost zero there at residue zero. Repeat the two-crossing transition, retaining only the minimum cost for each (current type, residue). This takes account of every possible vertex, even when the boundary visits the same vertex more than once. The check permits the exterior type on either sign, which only enlarges the search.

| Degree | 4 | 6 | 8 | 10 |
|---|---|---|---|---|
| Least return cost for $q=2$ | 12 | 12 | 12 | 14 |
| Least return cost for $q=3$ | 12 | 12 | 12 | 14 |

Hence $12V\le12(E-F)+12$. This says $V-E+F\le1$, contradicting Euler's formula $V-E+F=2$ for the sphere. Neither power can be trivial.

## Checks and formalization

The files [check12power.py](check12power.py) and [check12.py](check12.py) contain the integer checks. The [closed-diagram version](class12.md) also proves asphericity of the relative cellular model. This case is marked with a question mark in the $\{3,1\}$ row and $(K_6^-)$ column of [Bogley, Edjvet and Williams, Table 1](https://arxiv.org/pdf/1809.03460#page=24).

**Lean 4 has checked the two infinite-order claims.** From the workspace root run

```sh
cd lean
lake build
```

[Class12.Census.distinct_powers](../../lean/Class12/Presentation.lean) proves both injectivity claims in the quotient of signed words by the three relators and free cancellation. In the same file, `Class12.Census.infinite` proves that no finite list contains all its elements.

The theorem [Class12.infinite](../../lean/Class12/Model.lean) constructs three bijections $a,b,c$ satisfying the original relators everywhere. At one point the nonnegative powers of each witness have pairwise distinct images. For instance, reading $acbc^3$ from left to right gives $c(c(c(b(c(a(z))))))=z$. This fixes the multiplication convention explicitly. The axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. No Mathlib or external solver is needed.

### How the Lean proof replaces the topological step

The formal proof uses finite lists to establish exactly the Euler inequality needed in Sections 2 through 4. Here is the argument independently of the implementation.

1. Use pairs consisting of an offset modulo 24 and a positive word in the $e_i$, modulo insertion and deletion of the $R_i$. Acting by $b$ adds 4 to the offset, acting by $a$ adds 16, and acting by $c$ appends the current letter and adds 1. Two insertions at any cuts of a word can be performed in either order to give a common expansion. Induction then shows that equality in this quotient is equivalent to having a common expansion. The action satisfies $c^3acb=1$ by a single insertion. Since $a,b$ are bijections, this equality makes $c$ both injective and surjective. We may rotate the relation back to the census order.
2. For a hypothetical equality $W=1$, give a different edge number to every letter of a common expansion of $W$ and the empty word. Undoing the insertions in the two ways partitions the edges into positive squares $P$ on one side, and negative squares $Q$ and the rim $B$ on the other. Read all rows in positive order. Any binary edge coloring $X$ of sum zero on each row admits a binary potential $V$ with $V(\text{next edge})=V(\text{edge})+X(\text{edge})$ on every row, with addition modulo two. Just use the prefix sums of $X$ in the common expansion. Deleting a row of sum zero preserves every surviving prefix value.
3. This property survives removal of a folded pair. Reconnect corresponding edges of the two squares. A coloring after reconnection extends to the removed pair with equal values at corresponding positions. Adjust one shared edge to make both sums zero. The old potential agrees at that edge and therefore around both squares. It descends to the reconnected rows.
4. Let $p,q$ take each edge to the next edge in the respective partitions. The cycles of $v=p^{-1}q$ are the vertices. For any coloring, record its sums on $P$ and $Q$. These determine its sum on $B$. Subtract a fixed representative with those sums. The difference integrates to a potential, and $V(p(e))=V(q(e))$ makes $V\circ p$ constant on the cycles of $v$. Recording one bit per cycle recovers the potential, hence the original coloring. Complementing the potential lets us encode **one extra bit** at a chosen edge. If $E_0,V_0$ count edges and vertices before suppression, this gives
   $$2^{E_0+1}\le 2^{|P|+|Q|+V_0},\qquad V_0-E_0+(|P|+|Q|+1)\ge2.$$
5. To keep the same edge set in Lean, split a double arc at its degree-two vertex. Its original endpoint weights are 1 and 3. Put the new weights 3 and 9 at the intermediate vertex and give the second edge a budget of 6 on each side. This adds 12 to both the vertex cost and the available budget. Now every ordinary square has budget 12. The vertex estimate still gives $V_0-E_0+(|P|+|Q|+1)\le1$, the required contradiction.

[The Lean guide](../../lean/README.md) gives the individual lemmas and the finite distance checks. [The working log](WORKLOG.md) records the search and other experiments.
