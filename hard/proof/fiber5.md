# Class 5 from a free group automorphism

Write $G=\langle t,x\mid t^6,x^3t^2x^{-1}t\rangle$, $D=G'$ and $K=D'$ as in [the order-12 calculation](class5.md). We obtain a presentation of $D$ on five generators with six relators, and determine the full abelianization of a much deeper subgroup. Neither result decides the order of $G$.

## The index-12 subgroup in five generators

First omit $t^6$. Give $t$ weight 2 and $x$ weight $-3$. Set
$$z=(xt)^{-1},\qquad y=t z^{-2},\qquad y_i=z^i y z^{-i}.$$
Then $z$ has weight 1, $t=y z^2$, and $x=z^{-3}y^{-1}$. Move powers of $z$ to the right in the remaining relator. Its weight is zero and it becomes
$$y_{-3}^{-1}y_{-6}^{-1}y_{-9}^{-1}\,y_{-9}y_{-7}y_{-5}y_{-2}.$$
Cancel and shift the indices by seven to get
$$y_0 y_2 y_5=y_1 y_4.$$
This recursion works in both directions. The group with $t^6$ omitted is $F_5\rtimes\mathbb Z$, where $F_5$ is free on $y_0,\dots,y_4$ and $z$ acts by the automorphism
$$\phi\colon (a,b,c,d,e)\longmapsto(b,c,d,e,c^{-1}a^{-1}be).$$
Here $a,\ldots,e$ temporarily stand for $y_0,\ldots,y_4$. The inverse sends them to $(ade^{-1}b^{-1},a,b,c,d)$. This is also a direct presentation proof. Add the four generators $y_1,\ldots,y_4$ and their defining conjugation relations, and the shifted relator supplies the fifth conjugation relation.

Define
$$P_i=y_i y_{i+2} y_{i+4} y_{i+6} y_{i+8} y_{i+10},\qquad R_i=P_iP_{i+1}^{-1}.$$
In $G$ we have $P_0 z^{12}=1$, and by conjugation all $P_i$ coincide. For **any** integer $h$,
$$D\ \cong\ \langle y_0,\ldots,y_4\mid R_h, R_{h+1},\ldots,R_{h+5}\rangle.$$

To see sufficiency, call the group on the right $D_0$. There $P_h,\ldots,P_{h+6}$ have a common value $P$. The identity $P_{i+2}=y_i^{-1}P_i y_{i+12}$ gives
$$y_{i+12}=P^{-1} y_i P\qquad (h\le i\le h+4).$$
Since these five consecutive $y_i$ form a free basis before quotienting, this holds for every $i$. Starting at $P_h=P_{h+1}=P$ the identity for $P_{i+2}$ propagates the value $P$ both ways. Thus all $R_i$ vanish and $\phi$ and its inverse descend to $D_0$. Here $\phi(P)=P$ and $\phi^{12}$ is conjugation by $P^{-1}$.

In $D_0\rtimes_\phi\mathbb Z$ the element $P z^{12}$ is central and its cyclic subgroup meets $D_0$ trivially by projection to the integers. Killing it imposes $t^6=1$ and embeds $D_0$ with index 12. The quotient is cyclic of order 12, the full abelianization. This proves the assertion.

At $h=-10$ the cyclically reduced lengths are $11,8,9,9,10,10$. Whitehead moves and relator multiplications reduce the total length from 57 to 36. Eliminating a generator and repeating gives total length 32 on four generators. Several three-generator presentations have four relators of length nine. The checks below use the five-generator presentation directly.

## The index-82,904,796 subgroup

Write $K_0=K$ and $K_{j+1}=K_j^3[K_j,K]$. Then
$$[G:K]=156,\qquad [K:K_2]=3^{12},\qquad
\boxed{(K_2)_{\mathrm{ab}}\cong C_3^{60}}.$$

This last equality requires excluding every prime other than 3, as well as knowing the 3-part. Reproduction instructions are in [search/fiber5](search/fiber5/README.md).

### The 3-part

[GAP](search/fiber5/exp5.g) constructs $K$ on six generators with thirty relations. The lower exponent-3 quotients through stabilization have the same orders as in [the earlier computation](class5.md). Let $U$ be the maximal finite 3-group quotient of $K$ of order $3^{79}$. The image $U_2$ of $K_2$ in $U$ has order $3^{67}$ and abelianization $C_3^{60}$.

Every homomorphism of $K_2$ to a finite 3-group factors through $U_2$. Intersect the conjugates in $K$ of its kernel. There are only finitely many. The image of $K_2$ modulo this intersection embeds in a product of finite 3-groups. The quotient of $K$ by the same intersection is then an extension of a finite 3-group by a finite 3-group. Thus it factors through $U$. This proves the 3-part assertion and rules out a free abelian summand.

### Checking all other primes at once

Let $P=K/K_2$. It has exponent 3 and order $3^{12}$. Its center and derived group coincide and have rank six. GAP exports the [thirty relators and commutator coordinates](search/fiber5/k5data.py). The six generators of $K$ give the first six coordinates of $P$. The commutators of pairs, in lexicographic order, are the fifteen rows of six coordinates in the center.

Fix an algebraically closed field $k$ of characteristic different from 3, and a primitive cube root $\omega$. Each linear functional $\lambda$ on the center over $\mathbb F_3$ gives an alternating form $B$ on the six generator coordinates by applying $\lambda$ to commutators. The [representation generator](search/fiber5/irreps5.py) decomposes this form into
$$B=\sum_{j=1}^m(p_j q_j^{\,t}-q_j p_j^{\,t}).$$
It checks that the $2m$ vectors $p_j,q_j$, together with the remaining coordinate vectors selected by elimination, form a basis. For each vector $z$ in the span of the latter vectors take the matrices of degree $d=3^m$ whose row action on basis vectors is
$$e_u M_i=\omega^{z_i+u\cdot q(i)}e_{u+p(i)},\qquad
u\in\mathbb F_3^m,$$
where $p(i)$ and $q(i)$ collect the $i$th coordinates of their respective vectors. Products of the matrices obey the given commutator law. Cubes are identity. These relations with the central generators of order three give the whole presentation of $P$, since collecting letters gives at most $3^{12}$ words. The program also verifies directly that all thirty relators act trivially.

These matrices exhaust the representations needed for the regular action. For completeness, the $p(i),q(i)$ together span the full space of translations and diagonal characters, up to scalars. Summing characters isolates each diagonal matrix unit since $3$ is invertible in $k$, and translating gives all matrix units. Thus $k[P]$ maps onto each full matrix algebra. Two different $\lambda$ give distinct central scalars on some commutator. For fixed $\lambda$, two different $z$ give distinct scalars on a word with generator counts in the common kernel of $p,q$, by the basis check above. Therefore the kernels of these algebra maps are distinct maximal two-sided ideals, hence pairwise comaximal. The simultaneous map onto their product is surjective. The dimensions coincide by the count
$$1+2(364\cdot1^2 + 1521\cdot9^2 +195\cdot27^2)=3^{12}.$$
This proves the required decomposition. The factor two accounts for complex conjugate pairs of the integer representations, related by $\omega\leftrightarrow\omega^{-1}$.

For a nontrivial representation $M$ form the linear system for the six values of a crossed homomorphism $f$ with
$$f(gh)=f(g)+M(g)f(h).$$
At a positive occurrence of generator $i$ in a relator add the matrix of the preceding prefix in column block $i$. At a negative occurrence subtract the matrix of the prefix including that inverse letter. This gives a $30d$ by $6d$ matrix over $\mathbb Z[\omega]$. The $d$ principal solutions $f(g)=(M(g)-I)v$ account for a subspace of dimension $d$, since the nontrivial simple module has no fixed vector.

[The determinant test](search/fiber5/testminor.py) chooses $5d$ by $5d$ minors. It evaluates their norms as ordinary integer determinants by replacing each entry $a+b\omega$ by the block
$$\begin{pmatrix}a&-b\\ b&a-b\end{pmatrix}.$$
The [C++ routine](search/fiber5/minor.cpp) uses reduction modulo 7 only to choose row and column sets, and evaluates the resulting integer determinant with FLINT. For each of 2,080 cases the gcd of the norms, after removing powers of 3, is 1. At most eight minors per case were needed. No other prime can divide all the selected minors for either choice of primitive cube root. The system has rank exactly $5d$ in every such characteristic. For the trivial module use $K_{\mathrm{ab}}=C_3^6$. Consequently every crossed homomorphism to the regular module is principal.

Finally, a nonzero homomorphism $\eta:K_2\to(k,+)$ would contradict this. For each $u\in P$ choose a representative $r_u\in K$ with $r_1=1$. Define
$$f(g)(u)=\eta(r_u g r_{u\bar g}^{-1}),$$
where $\bar g$ is the image in $P$. This is a crossed homomorphism for the regular action $(M(g)v)(u)=v(u\bar g)$. Its restriction to $K_2$ evaluated at 1 is $\eta$, while a principal solution vanishes on $K_2$. This excludes every other prime and finishes the computation.
