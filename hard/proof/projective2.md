# Projective representations of class 2

Let $G=\langle a,x\mid a^3,\;a x a x^4 a x^{-1}\rangle$ and use the [subgroups and notation of class 2](class2.md). Let $M=G'$ and $D=M'$. Their indices in $G$ are 12 and 228. We use the elementary proof of perfectness at the end of [class2.md](class2.md).

**Theorem.** For any field $K$, every homomorphism $M\to\operatorname{PGL}_2(K)$ factors through the cyclic group $M/D$ of order 19. In particular neither $G$ nor its index-four subgroup $N$ has an almost simple quotient with socle $\operatorname{PSL}_2(q)$, for any prime power $q$.

## Choosing two generators

Recall $F=\ker(G\to C_3)$ with $a$ projecting to a generator and $x$ to the identity. Its abelianization is cyclic of order 76, with $x,axa^{-1},a^{-1}xa$ projecting to $1,49,45$ modulo 76. Indeed these satisfy the three equations, and their coefficient matrix has determinant of absolute value 76. Let $N$ be the kernel of $x\mapsto1,\ a\mapsto0$ modulo 4. Then $M=F\cap N$ since $G_{\mathrm{ab}}=C_{12}$. We have $F'\le M$, and $M/F'$ has order 19. As $F'$ is perfect by the polynomial argument (independently confirmed by [GAP](class2.g)), $D=M'=F'$.

Set $p=a,\ q=x^{-1}ax$ in $N$. Here the letter $q$ denotes a group element, unrelated to the field size in the theorem. For $a_i=x^{-i} a x^i$ we have $p=a_0,\ q=a_1$ and
$$T=pqp=x^{-4},\qquad a_{i+1}=a_i^{-1}T a_i^{-1},\qquad a_4=T p T^{-1}.$$
In particular $p,q$ generate $N$. Put
$$U=q p^{-1},\qquad V=p U p^{-1}=p q p.$$
Conjugation by $p$ cycles $U,V,(UV)^{-1}$, using $q^3=1$. These elements generate $M$, since together with $p$ they generate $N$ and they lie in the kernel of $N\to C_3$. Also $N'=M$ since in the abelianization of $N$ the relations $a_i a_{i+1}a_i=T$ give $a_i=a_0+iT$ additively, with $4T=3T=0$. Thus all $a_i$ have the same image.

The following two elements of $M$ have squares equal to 1.
$$d=(pq)^3=V U V^{-1}U^{-1},\qquad e=(a_1 a_2)^3=(VU)^2 V^{-2}U^{-2}.$$
For example $a_2=q^{-1}pqpq^{-1}$ is conjugate to $(pq)^2$ and has cube 1. Conjugation by $x^{-1}$ takes $d$ to $e$ and preserves $M,D$. Since $U,V$ generate $M$, the normal closure of $d$ in $M$ is $D$. The same therefore holds for $e$.

We need one more elementary fact. In any quotient of $M$ where $U^2=1$, the image is cyclic. Indeed conjugate $a_4 T p^{-1} T^{-1}=1$ by $p^2$ and write the result in $U,V$. The resulting word in ordinary powers is
$$V^{-2} U^{-2} V^{-1} U V U V^{-2} U^{-2} V U V U^{-1} V^{-2} U^{-2} V U^{-1}.$$
After imposing $U^2=1$ the relation becomes
$$1=V^{-3}(U V U^{-1} V^{-1})^2 U=V^{-3}U.$$
Here $[U,V]=d^{-1}$ has square 1. Hence $U=V^3$. By the cyclic action of $p$ the result holds equally when $V^2=1$ or $(UV)^2=1$. The [short independent checker](check2projective.py) verifies the substitutions directly in $C_3*C_3$.

## Trace proof

Work over an algebraic closure. Take determinant-one lifts $X,Y$ of the images of $U,V$ and put
$$r=\operatorname{tr}X,\quad s=\operatorname{tr}Y,\quad t=\operatorname{tr}(XY),\quad \delta=\operatorname{tr}(YX Y^{-1}X^{-1}).$$
Suppose the image of $D$ is nontrivial. Both $d$ and $e$ must have nonidentity projective images, since either normally generates $D$. Their determinant-one lifts are nonscalar matrices whose squares are scalar, so both lifts have trace zero by Cayley-Hamilton. In particular $\delta=0$.

In characteristic two, $\delta=2$ implies a common eigenline. Indeed $YX-XY=(YX Y^{-1}X^{-1}-I)XY$ is singular. For $X$ diagonal with distinct eigenvalues, singularity forces an off-diagonal entry of $Y$ to vanish. For $X$ a nonscalar upper triangular Jordan block it forces the lower left entry of $Y$ to vanish. Scalar $X$ is immediate. A triangular group is solvable and cannot contain a nontrivial perfect image, a contradiction.

In other characteristics use the identity
$$\operatorname{tr}\big((YX)^2Y^{-2}X^{-2}\big)=(1+rst)\delta-2rst.$$
For the details, $\delta=r^2+s^2+t^2-rst-2$ by expanding $Y^{-1}=sI-Y,\ X^{-1}=rI-X$. Substituting $Y^{-2}=sY^{-1}-I$ and $X^{-2}=rX^{-1}-I$ gives
$$\operatorname{tr}(YX Y^{-2} X^{-2})=rs\delta-2rs+t,\qquad
\operatorname{tr}(Y^{-2}X^{-2})=rst-r^2-s^2+2=t^2-\delta.$$
Now use $(YX)^2=tYX-I$. Both traces of the two chosen lifts of $d,e$ vanish, so $rst=0$. A traceless determinant-one matrix squares to $-I$. Consequently one of $U,V,UV$ has projective square 1. The preceding cyclicity argument again contradicts a nontrivial image of $D$. This proves the first assertion.

## Almost simple images and conjugate kernels

For completeness, write $S=\operatorname{PSL}_2(q)$, $q\ge4$. Its automorphisms act by projective semilinear transformations. Here is a direct justification. The Sylow subgroups in the defining characteristic are the conjugates of the translation group on the projective line. Its unique fixed point is infinity and its normalizer is the point stabilizer. The order formula for $S$ gives Sylow order $q$. Thus the permutation action by automorphisms on these subgroups extends the faithful natural action of $S$ on the line. The extended action is faithful too, since an automorphism acting trivially would fix every element of the faithful copy of $S$ by conjugation.

Normalize such a permutation by a projective linear transformation to fix $\infty,0,1$. It preserves the translations, hence its restriction $f$ to the affine line is additive. It preserves the two-point stabilizer of $\infty,0$, the multiplications by squares. Thus $f(st)=f(s)f(t)$ for every square $s$ since $f(1)=1$. In odd characteristic every element is a difference of squares, and in even characteristic all elements are squares. So $f$ is a field automorphism. The quotient by the projective linear group is cyclic.

For a homomorphism $G\to\operatorname{Aut}(S)$ or $N\to\operatorname{Aut}(S)$ the subgroup $M$ therefore maps into $\operatorname{PGL}_2(q)$ since $G'=N'=M$. The trace proof kills $D$. Both $G/D$ and $N/D$ are solvable, proving the assertion about almost simple quotients.

There is also a restriction on a simple quotient of $D$ itself. Let $L\triangleleft D$ have $D/L\simeq S$ and let $J$ be its stabilizer under conjugation by $G$. Write $m=[G:J]$. The distinct conjugate kernels give a quotient $S^m$ of $D$. Indeed the intersection of previous kernels maps either onto the next simple factor or trivially. In the second case the next map would factor through the preceding product, hence through a single coordinate by simplicity and the commuting factor images. Its kernel would repeat.

If $M$ is not contained in $J$, its orbit has length 19, so $19\mid m$. Otherwise $M$ acts on $D/L$ by automorphisms, with nontrivial action of $D$. The field component on $M$ must be nontrivial or the trace proof applies. This requires $19\mid [\mathbb F_q:\mathbb F_p]$. Also $J/M$ cannot have order divisible by three. An element inducing either nonidentity power of the shift of order three acts nontrivially on $M/D$ by the exponents $49,45$ above. This would put $M$ in $J'$ because $D$ is perfect, again killing the field component. Thus in the exceptional field-degree case $m$ is a multiple of three. In particular if the field degree is prime to 19 then $D$ maps onto at least 19 simultaneous copies of $S$ whenever it maps onto one.

The theorem leaves open the existence of homomorphisms defined only on $D$ whose kernels have large orbits. It does not decide whether $D$ is trivial.
