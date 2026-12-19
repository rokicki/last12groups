# Two-dimensional projective images of class 5

Let $G=\langle t,x\mid t^6,x^3t^2x^{-1}t\rangle$, $D=G'$ and $K=D'$ as in [class5.md](class5.md).

**Theorem.** Every homomorphism from $D$ to $\operatorname{PGL}_2(k)$, over any field, has an invariant line over the algebraic closure. It factors through $D/K'$ of order $13\cdot 3^6=9477$. In characteristic different from 3 it even factors through $D/K=C_{13}$.

This also gives an independent check of the [class 1 theorem for $J$](projective1.md). Reproduce both by running the [standalone checker](check5projective.py) from the handover directory.

~~~sh
python3 -B hard/proof/check5projective.py
~~~

It uses integer polynomial addition and multiplication. It requires no polynomial algebra package, external tables or stored proof search results.

## Three generators directly from the cover

The abelian cover, after filling the two $t$-cycles and contracting $X_0$, has the twelve relations
$$X_i X_{i+3} X_{i+6}=X_{i+10},\quad i\bmod 12,\qquad X_0=1.$$
Keep $a=X_3,b=X_8,c=X_{11}$ and use capitals for inverses. In the following order, each row determines one more generator from the previous ones.

| Row | Generator | Word |
|---|---|---|
|5|$X_5$|aCB|
|2|$X_2$|cA|
|11|$X_9$|cB|
|9|$X_7$|cBa|
|8|$X_6$|bccA|
|0|$X_{10}$|abccA|
|4|$X_4$|CBAAbC|
|1|$X_1$|cabc|

The remaining rows $3,6,7,10$ present $D$ with relators

~~~text
abccAcBCBAC
bccAcBcBaabc
cBaabccAcabcbcA
abccAcAbCB
~~~

The checker constructs them directly. Lift the images of $a,b,c$ over the algebraic closure to determinant-one matrices $X,Y,Z$. Each relator evaluates to $\epsilon_j I$ for some $\epsilon_j=\pm1$. The exponent rows are $(-1,-1,1),(1,0,5),(1,2,6),(-1,1,2)$. Changing signs of the three lifts adds combinations of the three columns modulo 2 to the sign vector. The last three rows have odd determinant. Thus it suffices to consider the two choices $(\pm1,1,1,1)$. In characteristic two they coincide.

## Trace equations over the integers

Use the seven variables
$$r,s,t,u,v,w,h=\operatorname{tr}(X),\operatorname{tr}(Y),\operatorname{tr}(Z),
\operatorname{tr}(XY),\operatorname{tr}(YZ),\operatorname{tr}(XZ),\operatorname{tr}(XYZ)$$
in that order. Each word trace is an integer polynomial in them. Inverses are removed by $X^{-1}=rI-X$ and its analogues. A repeated positive letter $T$ can be removed using
$$\operatorname{tr}(TUTV)=\operatorname{tr}(TU)\operatorname{tr}(TV)-\operatorname{tr}(U^{-1}V).$$
This follows by multiplying $TV+(TV)^{-1}=\operatorname{tr}(TV)I$ by $TU$ and taking the trace. The only remaining ordering of three distinct letters up to rotation satisfies
$$\operatorname{tr}(XZY)=rv+sw+tu-rst-h.$$
Indeed $YZ+ZY=(v-st)I+tY+sZ$ by Cayley-Hamilton.

Rotate a relator in every possible way and write each rotation as $LR$ with lengths differing by at most one. Then
$$\operatorname{tr}(LW)-\epsilon_j\operatorname{tr}(R^{-1}W)=0,\qquad W\in\{I,X,Y,Z\}.$$
These are the only input equations. In particular no assumption about linear independence of matrices is needed.

The checker eliminates the largest monomial first, ordering first by total degree then lexicographically by the sorted variable indices read backwards. Among rows with that leading monomial choose a row with the smallest absolute leading coefficient. Make it positive and subtract integral multiples of it, using rounded integer division to decrease the leading coefficient of each other row. Repeat until the column has just one pivot. After processing all columns, reduce the tails using the smaller pivots. For the next pass keep these rows and append each row of degree at most three multiplied by each of the seven individual variables.

Every row so obtained vanishes at any solution. In particular **no division of a polynomial by a nonunit is used**. A rounded quotient merely selects the integer multiplier of a row subtraction. After the initial reduction and three more passes the numbers of pivots are $154,246,358,418$ for each sign choice. The following four polynomials all have zero remainder.
$$\operatorname{tr}(XYZ)-\operatorname{tr}(XZY),\qquad
\operatorname{tr}([X,Y])-2,\quad\operatorname{tr}([Y,Z])-2,\quad\operatorname{tr}([Z,X])-2.$$
The same calculation with the [three cyclic relations for class 1](class1.md) has just one sign orbit and takes three passes, with $84,231,315$ pivots.

## From traces to an invariant line

For each pair $A,B$ the equation $\operatorname{tr}([A,B])=2$ gives
$$\det(AB-BA)=\det([A,B]-I)=0.$$
This implies a common eigenline. For diagonal $A$ with distinct eigenvalues the two off-diagonal entries of $B$ have zero product. For a nonscalar upper triangular Jordan block $A$, the lower left entry of $B$ must vanish. The case of scalar $A$ is immediate.

Suppose the three matrices have no common eigenline. Then the shared lines for the three pairs are distinct, and no matrix is scalar. Choose the lines for $(X,Y)$ and $(X,Z)$ as the first and second coordinate axes. Then $X$ is diagonal with distinct eigenvalues $\lambda,\mu$, $Y$ is upper triangular with $Y_{12}\ne0$, and $Z$ is lower triangular with $Z_{21}\ne0$. But
$$\operatorname{tr}(XYZ)-\operatorname{tr}(XZY)=(\lambda-\mu)Y_{12}Z_{21}\ne0.$$
This proves the claim in all characteristics.

A triangular projective group is a group of affine transformations. Its commutator subgroup consists of translations. Hence $K'$ lies in the kernel. The [abelianizations](class5.md) $D/K=C_{13}$ and $K/K'=C_3^6$ give the order bound. In characteristic different from 3 there are no nonidentity translations of order dividing 3, so $K$ maps trivially.

In particular $G$ cannot have an almost simple quotient with socle $\operatorname{PSL}_2(q)$. Its derived group would contain the simple socle, and would lie in the projective linear group because the field automorphisms form a cyclic group. See [the elementary semilinear argument](projective2.md). The calculation does not exclude simple quotients defined only on $K$.

[Discovery notes and scripts](search/characters/README.md) record the alternative shorter presentation and unsuccessful elimination methods.
