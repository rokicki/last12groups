# One matrix lemma for classes 1 and 5

**Theorem.** In dimensions 2 and 3, over every field, all projective representations of the two groups below factor through the indicated metabelian quotients.

| Group | Presentation | Quotient by the second derived group |
|---|---|---|
| Class 1 | $\langle t,b\mid t^6,b^3 t b^{-2}t^2\rangle$ | order 114 |
| Class 5 | $\langle t,x\mid t^6,x^3t^2 x^{-1}t\rangle$ | order 156 |

In particular this excludes simple quotients of either group isomorphic to simple $\operatorname{PSL}_3(q)$ or $\operatorname{PSU}_3(q)$. It concerns representations of the whole group. The separate dimension-two theorems for [class 1](projective1.md) and [class 5](projective5.md) also apply on their derived subgroups.

## The common equation

Choose invertible lifts over the algebraic closure and scale the lift $T$ of $t$ so $T^6=I$. Put $D=T^{-1}$. In class 1 the lift $B$ of $b$ satisfies
$$B^3\ \sim\ D^2 B^2 D,$$
where $\sim$ denotes equality up to a nonzero scalar. Thus $M=B^2$ commutes with $N=D^2 M D$. Any subspace invariant under $M,D$ is invariant under $B$, since $B\sim M^{-1}N$.

In class 5 the lift $X$ satisfies $X^3\sim D X D^2$. Transpose this equation and replace $D$ by $D^{\mathsf T}$. Again $M=X^{\mathsf T}$ commutes with $N=D^2 M D$. The annihilator of an invariant subspace for the transposed matrices is invariant under the original ones.

## Lemma

Let $D^6=I$, and let $M$ be invertible in dimension two or three. Suppose
$$M(D^2 M D)=(D^2 M D)M.$$
If $D^2$ and $D^3$ are both nonscalar, then $M,D$ have a common proper nonzero invariant subspace over the algebraic closure.

### At most two distinct eigenvalues, diagonalizable case

A scalar $D$ is already excluded. For two eigenvalues write $D=\operatorname{diag}(\alpha I,\beta I)$ and let the off-diagonal blocks of $M$ be $U,V$. At least one block of $D$ has size one. The diagonal block of the commutation equation on the other side gives $\alpha\beta(\beta-\alpha)UV=0$ or its counterpart with $VU$. This outer product vanishes, so one of $U,V$ vanishes. A coordinate subspace is invariant.

### Three distinct eigenvalues

Assume irreducibility. Write $D=\operatorname{diag}(b_1,b_2,b_3)$, $M=(m_{ij})$ and $m_i=m_{ii}$. Here the characteristic cannot be 2 or 3. In characteristic 3 there are at most two sixth roots. In characteristic 2 a diagonal $D$ has $D^3=I$.

The directed graph with arrows $i\to j$ for $m_{ij}\ne0$ must be strongly connected, since a proper nonempty set of indices with no incoming arrows would give an invariant coordinate subspace. Define
$$c_{ij}=b_i b_j(b_j-b_i),\qquad P=b_1 b_2 b_3.$$
The diagonal entries of $MN=NM$ give
$$c_{12}m_{12}m_{21}=c_{23}m_{23}m_{32}=c_{31}m_{31}m_{13}=\kappa.$$

If $\kappa=0$, the arrows between distinct vertices form a directed three-cycle. For each two-edge path $i\to k\to j$ the missing entry $m_{ij}=0$ gives $(b_k^2 b_j-b_i^2 b_k)m_{ik}m_{kj}=0$. Thus $b_i^3=P$ for all $i$, contrary to the hypothesis on $D^3$.

Consequently all six off-diagonal entries are nonzero. Take $(i,j,k)$ in cyclic order, and put $v=m_{13}m_{32}m_{21}/\kappa$. Then $m_{ik}m_{kj}/m_{ij}=c_{ij}v$. The $(i,j)$ entry of $MN-NM$ divided by $(b_j-b_i)m_{ij}$ is
$$b_i^2 m_i+b_j(b_i+b_j)m_j+P(b_j b_k-b_i^2)v=0.$$
For the three cyclic choices the determinant of this linear system in the three $m_i$ is
$$P^2+P(b_1+b_2)(b_2+b_3)(b_3+b_1)
=P(b_1+b_2+b_3)(b_1 b_2+b_2 b_3+b_3 b_1).$$

The determinant is nonzero. If two eigenvalues are opposite, the product-of-sums expression on the left gives $P^2$. Otherwise the three sixth roots use one root from each opposite pair. Up to scaling and permutation they are either the three cube roots of unity, excluded by the hypothesis on $D^3$, or $1,\zeta,\zeta^2$ with $\zeta$ a primitive sixth root. In the latter case the two sums on the right are $2\zeta$ and $2\zeta^2$.

The unique solution is $m_i=c_{jk}v$, by substitution. In particular $m_{ik}m_{kj}=m_k m_{ij}$ for all three cyclic choices. Repeating the same argument with cyclic order reversed gives the same identities for the three other choices. Since all entries off the diagonal are nonzero, these identities also give $m_i m_j=m_{ij}m_{ji}$ for $i\ne j$. Thus every two-by-two minor of $M$ vanishes, contradicting invertibility.

### Nondiagonalizable case

This can occur only in characteristic 2 or 3. If there is just one eigenvalue, $D^2$ is scalar in characteristic 2 or $D^3$ is scalar in characteristic 3. Otherwise we are in dimension three. After scaling and changing basis write
$$D=\begin{pmatrix}1&1&0\\0&1&0\\0&0&\lambda\end{pmatrix},\qquad
M=\begin{pmatrix}a&b&c\\d&e&f\\g&h&j\end{pmatrix}.$$
Here $\lambda^2+\lambda+1=0$ in characteristic 2 and $\lambda=-1$ in characteristic 3. The $(2,1)$ entry of $MN-NM$ gives $d^2=fg$ in both cases. If $d=0$, then $g=0$ gives the invariant first axis, or $f=0$ gives the invariant plane spanned by the first and third axes. Otherwise $d,f,g$ are nonzero. Conjugating by $I-(c/f)E_{12}$ leaves $D$ fixed, preserves $d,f,g$ and makes $c=0$.

* In characteristic 2 the first two entries of the first row of $MN-NM$ now give $ad=0$ and $a^2+ae+bd=0$. Hence $a=b=0$.
* In characteristic 3 the entries $(2,3),(3,1),(3,3)$ give $ef=0$, $(d-j)g=0$ and $fh=0$. Thus $e=h=0$ and $j=d$. The entries $(1,1),(1,3)$ reduce to $-ad=0$ and $bf=0$.

Either way the first row of $M$ vanishes, again impossible. This proves the lemma. [A small polynomial check](check3common.py) verifies the linear system and these entry calculations by exact polynomial arithmetic in SymPy.

## Applying the lemma

If $t^2$ has trivial projective image, the first relator involving $b$ gives $b=t^{-1}$ projectively in class 1. In class 5 it gives $x^2=t^{-1}$. In either case the image is cyclic.

If $t^3$ has trivial projective image, the equations become $b^3=t b^2t^{-1}$ and $x^3=t^{-1}x t$ respectively. Iterating three times gives $b^{19}=1$ and $x^{26}=1$ respectively. In each case $t$ normalizes the cyclic subgroup of the other generator, so the image is metabelian.

In the remaining case the lemma gives reducibility. On a two-dimensional invariant subspace or quotient the same argument applies to the induced projective representation. In dimension two the reducible case is triangular. To obtain a full invariant flag in dimension three we must also show triangularizability of a two-dimensional block on which $t^3$ is scalar.

On the two-dimensional block, when $t^3$ is scalar, the cyclic normal subgroup just exhibited has either one eigenline, two eigenlines, or acts by scalars. In the last case simply choose an eigenline of $t$. In the other cases $t$ fixes an eigenline because its projective order divides three. Thus every two-dimensional block is triangularizable. The entire reducible representation is therefore triangularizable.

The derived group of a triangular projective image is contained in the image of the upper unitriangular matrices, hence nilpotent. The abelianization of the original derived group is cyclic, of order 19 in [class 1](class1.md) or 13 in [class 5](class5.md). A nilpotent group with cyclic abelianization is cyclic. Indeed, modulo its third lower central subgroup the commutator subgroup is central, so the group there is generated by one element and central elements. The second and third lower central subgroups thus coincide, and nilpotence makes them trivial. This proves the factorization. The quotient orders follow by multiplication by 6 or 12 respectively.
