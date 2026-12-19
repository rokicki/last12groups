# Class 21 is infinite

**Claim.** The [census presentation](../../results/class12.txt#L3758) `aaaa ababABBB` presents an infinite group
$$G=\langle a,b\mid a^4,\ a b a b a^{-1} b^{-3}\rangle.$$

**Lean 4 has checked infinitude for this exact presentation.** From the workspace root run `cd lean && lake build`. The theorem [Class21.Census.infinite](../../lean/Class21/Presentation.lean) uses the alternative argument of section 7. The [Lean guide](../../lean/README.md#class-21-proof-guide) explains how it represents diagrams and checks the inequalities. Explicit infinite-order witnesses and the free subgroup are separate consequences proved below.

There is one finite calculation in this proof. From the workspace root run

```sh
python3 -B hard/proof/check21.py
```

The [checker](check21.py) uses the Python standard library, the literal second relator and [a table of integers](weights21.txt). The unit is 8 and all table values lie between $-3$ and $12$. All comparisons are exact. The LP that found the weights is unnecessary for verification. Section 6 proves that the census generator $b$ itself has infinite order.

## 1. The four pentagons

Send $a$ and $b$ to 1 modulo 4. In the four-sheeted cover of the presentation complex the $a$-edges form one circuit. Keep one of the four discs filling this circuit, discard the other three and contract the filled circuit. This preserves the fundamental group. There is one vertex and four oriented edges $e_i$, one for each $b$-edge starting at level $i$ modulo 4. The four ordinary faces read

$$R_s=e_s\, e_{s+2}\, e_{s+1}^{-1}\, e_s^{-1}\, e_{s-1}^{-1},\qquad s\in\mathbb Z/4.$$

For example, the lift starting at level zero gives $s=1$. The resulting complex $X$ has Euler characteristic $1-4+4=1$. Its fundamental group $K$ is the kernel of the map to $C_4$.

The kernel is nontrivial. In $S_3$ send $a,b$ to two distinct transpositions. The second relator becomes $(ab)^3$, so this gives a nonabelian image. If $K$ were trivial the group would be cyclic.

It suffices to exclude all nonempty reduced spherical diagrams over $X$. Indeed, this gives diagrammatic reducibility and hence $\pi_2(X)=0$, the standard implication recalled before [Theorem 3.4 of Bogley, Edjvet and Williams](https://arxiv.org/pdf/1809.03460). If $K$ were finite of order $h$, the universal cover would then be a finite simply connected two-complex with $H_2=0$ by Hurewicz. Its Euler characteristic would be both 1 and $h\chi(X)=h$. This would give $K=1$, a contradiction.

## 2. The three shapes

Suppose there is such a diagram. Orient the sphere and use the induced boundary order on every face. A row is a cyclic reading of $R_s$ or its inverse. Number the slots of the positive word $0,1,2,3,4$. Their signs and label offsets are

$$
\begin{array}{c|rrrrr}
\text{slot}&0&1&2&3&4\\
\text{sign}&+&+&-&-&-\\
\text{offset}&0&2&1&0&3
\end{array}
$$

There is no degree-one vertex since the words are cyclically reduced. A degree-two vertex forces a common two-edge run across two sides. Compare the runs with one reversed and inverted. The signs must agree and the offsets must differ by a single constant. Matching the same oriented position would force the same $s$ and give a cancellable pair. The only two-edge possibility, up to orientation, is slots $23$ against $34$. No three-edge run is possible. The checker tests all these assertions directly.

Suppress degree-two vertices. The two possible runs overlap, so at most one is suppressed per face. The diagram now has all vertex degrees at least 3 and still has Euler characteristic 2. Call its edges arcs. Number the corners of the three possible positive shapes by the following tags. Each tag is at the **end** of the indicated incoming arc.

| Tags in order | Incoming slots | Turns modulo 4 |
|---|---|---|
| 0, 1, 2, 3, 4 | 0, 1, 2, 3, 4 | 1, $-1$, 0, 0, 1 |
| 5, 6, 7, 8 | 0, 1, 2, 34 | 1, $-1$, 0, 1 |
| 9, 10, 11, 12 | 0, 1, 23, 4 | 1, $-1$, 0, 1 |

On an inverse face reverse the order and replace each tag $i$ by $\bar i=-1-i$. This refers to the same corner with opposite orientation. Its incoming arc is the reversed inverse of the former outgoing arc. Its turn changes sign. Write $N(i)$ and $P(i)$ for the next and previous tags on that oriented face.

The turn at a corner is the level at the start of its outgoing arc minus the level at the end of its incoming arc, before contracting the $a$-circuit. For example $e_s$ ends at $s+1$ and $e_{s+2}$ starts at $s+2$, giving turn 1. The turn is independent of the face offset $s$. Around a vertex the turns sum to zero modulo 4 because each endpoint is matched to the identical endpoint across the intervening arc.

## 3. Local weights

Let $L(i)$ be the possible tags immediately preceding $i$ in cyclic vertex order. Thus $l\in L(i)$ if the outgoing arc of $l$ can be glued to the incoming arc of $i$. Use precisely the sign, offset and reduction tests above. Write $R(l)=\{i:l\in L(i)\}$.

The table has two kinds of entries. $V$ gives a charge at an endpoint of an arc and $F$ gives an allocation from one of its incident faces. Here is the indexing convention, which matters for the check.

* At one endpoint of a given arc the successive tags are $a,l,i,b$ in vertex order. Put $j=P(i)$ and $r=N(l)$. At the other endpoint the successive tags are $c,j,r,d$. These local letters stand for tags. A vertex of degree 3 repeats its first tag in the fourth place.
* The endpoint charges are $V(a,l,i,b)$ and $V(c,j,r,d)$. They are nonnegative.
* The face containing $j,i$ allocates $F(c,l,i,b)$ to this arc. The face containing $l,r$ allocates $F(a,j,r,d)$. These allocations may have either sign.

The first line of the table gives a positive integer unit $D$. Each remaining line gives the entry kind, its four indices and its integer value. Reversing the picture preserves the values, so the checker expands entries by

$$
\begin{aligned}
V(a,l,i,b)&=V(\bar b,\bar i,\bar l,\bar a),\\
F(c,l,i,b)&=F(\bar b,\overline{N(l)},\overline{P(i)},\bar c).
\end{aligned}
$$

## 4. Three finite inequalities

**Across an arc**, the checker verifies

$$V(a,l,i,b)+V(c,j,r,d)\le F(c,l,i,b)+F(a,j,r,d).$$

It tries every $l\in L(i)$ and every independent choice $a\in L(l)$, $b\in R(i)$, $c\in L(j)$, $d\in R(r)$. This includes all actual arcs, even if some of their incident faces or vertices coincide.

**On a face** of length $n$, write $i_k$ for its successive tags. Choose the neighboring tags $l_k\in L(i_k)$ independently, with indices cyclic modulo $n$. Its allocation satisfies

$$\sum_k F(l_{k-1},l_k,i_k,N(l_{k+1}))\le (n-2)D.$$

Indeed $l_{k-1}$ precedes the previous corner of this face at the other end of the arc, and $N(l_{k+1})$ follows $i_k$ around its vertex. The checker tries every choice on both orientations of all three shapes.

**At a vertex**, the charges sum to at least $2D$. To check walks of arbitrary length, use a directed graph with states $(a,l,i)$ of three successive corners. An edge to $(l,i,b)$ costs $V(a,l,i,b)$ and adds the turn of $i$ to a residue modulo 4. Each actual vertex gives a closed walk of length at least three and total residue zero in this graph.

For each possible start, use shortest paths with an additional residue coordinate and a depth coordinate $0,1,2$ where 2 means at least two prior edges. Check every step returning to the starting triple and residue zero from depth 2. It suffices to consider walks starting at their least numbered triple because a cyclic walk can be rotated. Nonnegativity allows stopping above $2D$. Two partial walks reaching the same state, depth and residue admit the same continuations, so retaining only the cheaper one is safe. This argument also covers cycles of zero charge and repeated visits to a vertex.

The independent check covers 513,664 oriented arc configurations, 105,984 face configurations and 1,388 starting triples. The least return cost is exactly $2D$.

## 5. The contradiction

Let $v,e,f$ be the numbers of vertices, arcs and faces after suppression. Summing the vertex inequalities, then the arc inequalities, then the face inequalities gives

$$2Dv\ \le\ \sum_{\mathrm{endpoints}} V\ \le\ \sum_{\mathrm{sides}} F\ \le\ D(2e-2f).$$

This forces $v-e+f\le 0$, contrary to the Euler characteristic of the sphere. Hence $X$ is diagrammatically reducible and $G$ is infinite.

The [working log](WORKLOG.md) records how the integer certificate was found.

## 6. The generator $b$ has infinite order

Here is a way to extract an explicit witness from the proof. The kernel $K$ has no nonidentity element of finite order. For completeness this uses only the exact cellular chain sequence of the universal cover with coefficients in $\mathbb F_p$,
$$0\longrightarrow C_2\xrightarrow{\partial}C_1\xrightarrow{\partial}C_0\xrightarrow{\epsilon}\mathbb F_p\longrightarrow0.$$
Exactness follows from simple connectivity, $\pi_2=0$, Hurewicz and the universal coefficient theorem.

Suppose that $K$ contains $w$ of prime order $p$. Its action by deck transformations permutes lifts of each cell in free orbits of size $p$. Put $N=w-1$ and $S=1+w+\cdots+w^{p-1}$. On each chain group, $\ker N=\operatorname{im} S$ and $\ker S=\operatorname{im} N$. Indeed the former consists of the constant vectors on each orbit, and the latter of the vectors summing to zero on each orbit.

Take a vertex $v$. Lift $Nv$ to a chain $c$ with $\partial c=Nv$. Then $\partial Sc=0$, so $Sc=\partial d$ for some $d$. Injectivity in degree 2 gives $Nd=0$, hence $d=Sd'$ for some $d'$. Now $S(c-\partial d')=0$, so $c-\partial d'=Nc'$ for some $c'$. This gives $N(v-\partial c')=0$. The chain $v-\partial c'$ must be an orbit sum, whose augmentation is zero in $\mathbb F_p$, yet its augmentation is 1. This excludes all prime orders and therefore all nontrivial finite orders in $K$.

In particular every $g\in G$ with $g^4\ne 1$ has infinite order, since $g^4\in K$. The $S_3$ quotient already detects $ba^{-1}$ and $ab$ this way. To detect $b$ itself use the following permutations with products acting from left to right, as in GAP.

$$a=(2\,4)(3\,6)(5\,7),\qquad b=(1\,2\,5\,6\,8\,7\,4\,3).$$

They satisfy $a^4=abab a^{-1}b^{-3}=1$ and give $b^4=(1\,8)(2\,7)(3\,6)(4\,5)$. Thus **$b$ has infinite order**. These last permutation checks are included in [check21.py](check21.py).

## 7. An alternative integer argument for infinitude

The following proof from the no-sphere result avoids Hurewicz and the Euler characteristic of a covering space. It is the argument used in [Charges.lean](../../lean/Class21/Charges.lean).

Give the lift of $R_0$ starting at the identity of $K$ charge 1 and all other lifts of all $R_s$ charge 0. A reversed face receives the negative charge. Every closed spherical diagram has total charge zero. Indeed a cancellable pair has opposite charges since it uses the same lifted face. Removing the pair preserves the total charge, and a nonempty reduced sphere was excluded in sections 2 through 5.

Choose a representative path from 1 to each $g\in K$. For each directed edge $e_i$ from $g$, compare the chosen path to $g$ extended by this edge with the chosen path to $ge_i$. Use the signed sum of charges in a derivation between these two paths as the edge value. This is independent of the derivation since two such derivations give a closed diagram. Inverse edges have opposite values and summing round any lifted pentagon gives its prescribed charge, up to the fixed choice of sign for derivations. In the Lean convention insertion of a positive pentagon when going from the empty word to the relator has positive charge, so traversing that pentagon and reducing it gives negative charge.

If $K$ were finite, let $f_i$ be the sum over $g\in K$ of the edge values for $e_i$. Every fixed prefix permutes the starting points. Thus summing over lifts of each $R_s$ gives
$$f_{s+2}-f_{s+1}-f_{s-1}=-[s=0].$$
Subtract the equations for odd $s$ from the sum for even $s$. The result is $3(f_0-f_1+f_2-f_3)=-1$, impossible in the integers. In Lean a path derivation is represented by a common expansion obtained by inserting positive pentagons and inverse pairs. The proof of the displayed contradiction uses the consistency hypothesis for those insertions.

## 8. Direct boundary proof for $ba^{-1}$

The loop $e_0$ is the image of $ba^{-1}$ after contracting the filled circuit. A separate [boundary certificate](edge21_0.txt) extends [the second interior table](search/nonnegative21.txt). Run the exact check from the root by

~~~sh
python3 -B hard/proof/check21power.py
~~~

If a positive power $e_0^m$ were trivial, take a least-area filling and orient the sphere so that the exterior face reads that positive power. Two sides of the exterior cannot be paired to one another. Its successive indices agree, which never happens on a two-edge run of consistently signed edges of an ordinary relator. Therefore the exterior has no degree-two corners. Use the additional tag 13 for this face. Its turn is $-1$ and its next and previous tags are also 13. It can match any single negative letter.

In the enlarged table the unit is $D=660$. The interior table is scaled by 11. The same three local checks work, except for the new exterior face. If the previous, current and next neighbors there are $c,l,a$, its allocation satisfies
$$F(c,l,13,N(a))\le 649+P(l,a)-P(c,l).$$
Summing telescopes to $649m$. The independent check covers 1331 exterior triples, 790040 arc configurations, 138748 ordinary face configurations and 1672 starting vertex windows. The minimum vertex cost is 1320. If $f$ now counts only the ordinary faces, summation gives
$$2D v\le D(2e-m-2f)+649m.$$
This contradicts $v-e+f=1$. This proof does not need a finite permutation image.

The same script also checks a different exterior for $ba^2$. Its image modulo 4 is 3, so an exponent giving the identity would have to be divisible by four. The exterior then reads $e_0 e_3 e_2 e_1$ repeated, with index step 3 and turn 2. This step again precludes a common two-edge run. The [extra table](edge21_3.txt) has unit and exterior price both 11520, and the minimum vertex cost is 23040. The inequality would still force $v-e+f\le 0$. Thus $ba^2$ has infinite order as well.

## 9. A free subgroup

The strict inequality $649<660$ for the first exterior allows a stronger conclusion. With both signs permitted, the [mixed boundary argument](free21.md) proves that $e_i^{211}$ for the four indices freely generate a subgroup, where $e_i=a^i b a^{-(i+1)}$. This also gives a direct proof that $G$ is infinite.
