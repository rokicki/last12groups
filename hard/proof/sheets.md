# Four sheets give an embedding of class 1

The map below is injective for every pair of odd parameters. It extends over the shifts. Thus **the entire class 1 presentation embeds into the order-three shift extension of $F^{1/5}(3)$**. Its image is a retract of a subgroup of index four.

One practical consequence is
$$
 \boxed{\ \operatorname{ord}_{\text{class 1}}(b)
          =\operatorname{ord}_{F^{1/5}(3)}(x^2).\ }
$$
Here $b$ in the box means the second letter of the census presentation $a^3=ab ab^3ab^{-2}=1$. Both orders are infinite by [the proof for class 1](infinite1.md). This also proves infinite order of the generators and trivial pairwise intersection of their cyclic groups at $F^{1/5}(3)$.

## The general statement

Let $k,q$ be odd integers, $k>0$, and put
$$
 b=(k+q)/2,\qquad m=b-k .
$$
There are no coprimality or sign requirements for the proof. Define two groups
$$
 \begin{aligned}
 G&=\langle A,B,C\mid A^k B^b=C^m,\quad\text{cyclic shifts}\rangle,\\
 F&=\langle x,y,z\mid x^q y^k=z^q,\quad\text{cyclic shifts}\rangle .
 \end{aligned}
$$
Write $\widehat G,\widehat F$ for their split extensions by the shifts $\sigma,\rho$ of order three, acting by left conjugation and cycling the listed letters. The embedding $\Phi\colon\widehat G\to\widehat F$ is
$$
 A\mapsto x^{-2},\quad B\mapsto z^{-2},\quad
 C\mapsto x^{-k}y^{-2}x^k,\quad
 \sigma\mapsto z^k\rho^{-1}.
$$
For class 1 take $k=1,q=5$ and identify $a=\sigma$ and the second census generator with $A$ as in [the class 1 proof](infinite1.md).

## First change the generators of the target

Use
$$
 u=x,\qquad v=z,\qquad t=x^{-k} y x^k,\qquad s=z^k\rho^{-1}.
$$
Then $\widehat F$ has the following presentation.
* $s^3=1$ and $s$ cycles $u,v,t$ by left conjugation.
* $u^k t^k v^k=1$.
* $u^{-2},v^{-2},t^{-2}$ satisfy the three relations for $A,B,C$ in $G$.

Here is a check in both directions. Telescoping the three expressions $x^k=z^{-q}y^q$, $z^k=y^{-q}x^q$, $y^k=x^{-q}z^q$ gives
$$
 x^k z^k y^k=1,\qquad\text{equivalently}\qquad u^k t^k v^k=1 .
$$
Conversely set $x=u,z=v,y=u^k t u^{-k}$. Assuming the product relation, the three grid relators have the following expansions.
$$
 \begin{aligned}
 u^{-2k}v^{-2b}t^{2m}
   &=x^{-2k}(z^{-q}y^q x^{-k})x^{2k},\\
 v^{-2k}t^{-2b}u^{2m}
   &=z^{-k}y^{-q}x^q,\\
 t^{-2k}u^{-2b}v^{2m}
   &=z^k(y^{-k}x^{-q}z^q)z^{-k}.
 \end{aligned}
$$
For example in the first line use $z^{-k}x^{-k}=y^k$. The right sides are one precisely when the three original relators hold. This proves the assertion without shifts.

The element $s$ has cube $z^k y^k x^k=1$. It cycles $u,v,t$, since $z^k y z^{-k}=x^{-k}y x^k$. Conversely $z^{-k}s$ has cube $v^{-k}t^{-k}u^{-k}=1$. It takes $x$ to $z$ and $z$ to $y$ by left conjugation, hence $y$ to $x$. It recovers $\rho^{-1}$. This proves the presentation, and $\Phi$ is now visibly a homomorphism.

## Four copies

Act on the right on pairs $(i,h)$ with $i=0,1,2,3$ and $h\in\widehat G$. Read words from left to right. Each generator permutes the four sheets. It also multiplies the second coordinate on the right by an element specified by the starting sheet.

For $u,v,t$ change the sheet by bitwise exclusive or with $1,2,3$, respectively. In the following table the entries are the exponents for $u^k,v^k,t^k$.
For $u,v,t$ themselves **add $(k-1)/2$ to every entry**. Use powers of $A,B,C$ in the respective columns.

| Sheet | $u^k$ | $v^k$ | $t^k$ |
|---:|---:|---:|---:|
| 0 | $-b$ | $-b$ | $-b$ |
| 1 | $m$ | $0$ | $-k$ |
| 2 | $-k$ | $m$ | $0$ |
| 3 | $0$ | $-k$ | $m$ |

Each pair of entries interchanged by its column permutation has sum $-k$. After the addition their sum is $-1$. Thus $u^2,v^2,t^2$ preserve every sheet and multiply by $A^{-1},B^{-1},C^{-1}$ on every sheet. This verifies the grid relations, and also shows that the table for the $k$-th powers is correct.

The product $u^k t^k v^k$ preserves each sheet and gives the following right multipliers.

| Starting sheet | Multiplier |
|---:|---|
| 0 | $A^{-b} C^{-k} B^m$ |
| 1 | $A^m C^{-b} B^{-k}$ |
| 2 | $A^{-k} C^m B^{-b}$ |
| 3 | $1$ |

The first three are one by the three grid relations. The last is empty.

Finally let $s$ act on sheets by the cycle $1\to3\to2\to1$ fixing 0, and multiply by $\sigma$ everywhere. Then $s^3=1$. The table and $\sigma A=B\sigma$, $\sigma B=C\sigma$, $\sigma C=A\sigma$ give $su=vs$, $sv=ts$, $st=us$. This is an action of $\widehat F$.

## Reading off the retraction

The subgroup $L$ stabilizing sheet zero has index four. Its multiplier on sheet zero defines a homomorphism $R\colon L\to\widehat G$. All four images under $\Phi$ preserve sheet zero, and
$$
 R\Phi(A)=A,\quad R\Phi(B)=B,\quad R\Phi(C)=C,\quad
 R\Phi(\sigma)=\sigma.
$$
Thus $R\Phi$ is the identity, proving the claim. Restricting to $F$ and $G$ works too. In that case the subgroup of index four is the kernel of the parity map onto $C_2^2$.

In particular the grid generators have infinite order if and only if the fractional Fibonacci generators do. The property that distinct generators generate cyclic subgroups with trivial intersection also passes from $G$ to $F$ when the generators have infinite order. Indeed an equality $x^i=z^j$ gives $A^i=B^j$ after taking inverse squares and using injectivity. The other direction uses the same pair and the cyclic symmetry. The order of a group alone needs more care. Even if $G$ were finite, the kernel of $R$ might still be infinite.
