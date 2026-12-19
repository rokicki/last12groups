# Class 1 at index six

Let $J$ be the commutator subgroup of class 1. The [elementary argument for the whole group](class1.md) does not directly cover representations defined only on $J$.

**Theorem.** Every homomorphism $J\to\operatorname{PGL}_2(K)$, over any field $K$, has a common invariant line over the algebraic closure. It factors through the known quotient $11^3\!:\!19$ of $J$.

An independent certificate uses ordinary integer arithmetic. From the handover directory run

~~~sh
python3 -B hard/proof/check1projective.py
~~~

The checker reads [unit1.txt](unit1.txt) and has no other dependencies.

## A generating pair and two identities

Use $x_i=t^i b^2 t^{-i}$ from [the cyclic presentation](class1.md), with indices modulo six. Recall
$$x_i^2=x_{i+4} x_{i+3}^{-1} x_{i+1},\quad
x_{i+4}x_{i+3}=x_i x_{i+4},\quad x_i^3=x_{i+4}x_{i+1}.$$
The last two follow by pairing opposite equations, as shown there. Let
$$u=x_0^{-1},\qquad v=x_1^{-1}x_5.$$
Then
$$x_1=u^{-1}v^{-1}u^3v^{-2}u^{-1}.$$
This puts all generators in $\langle u,v\rangle$. Indeed $x_0=u^{-1}$, $x_5=x_1v$, $x_4=x_0^3x_1^{-1}$, $x_2=x_0x_5x_0^{-1}$ and $x_3=x_4^{-1}x_0x_4$.

In the next two words use lowercase x for $u$ and y for $v$ and uppercase for inverses.

~~~text
XyyXXXyxYxyyXXXyxyX
YxxxYYXyxyXYxxxYYxYxxxYY
~~~

Both words are 1 in $J$. Only these consequences are needed. The first part of [the checker](check1projective.py) proves the expression for $x_1$ and both identities in 4, 9 and 14 substitutions respectively. Each substitution replaces a prefix $L$ by $R$ for which $LR^{-1}$ is a cyclic rotation of one of the three displayed identities or its inverse. Cyclic rotation, free and cyclic reduction preserve triviality.

## The trace calculation

Work over the algebraic closure. Choose determinant-one lifts $X,Y$ of the projective images of $u,v$. Each identity evaluates to $\pm I$. The exponent rows are $(-5,6),(9,-7)$ and their determinant is $-19$, odd. Thus changing the two signs of the lifts makes both words evaluate to $I$. In characteristic two the signs already coincide.

Suppose there is no common invariant line. Then $I,X,Y,XY$ are linearly independent. To see this for diagonal $X$ with distinct eigenvalues, both off-diagonal entries of $Y$ are nonzero. Looking at the two off-diagonal entries of a linear combination gives zero coefficients for $Y,XY$, and the other two vanish as well. In the Jordan case use $I,N,Y,NY$ with $X=\lambda I+N$, $N$ the standard upper triangular nilpotent. The lower left entry of $Y$ is nonzero. The lower left and lower right entries first force the coefficients of $Y$ and $I$ to vanish. The first row then forces the others to vanish. Scalar $X$ is impossible under the hypothesis.

Put $r=\operatorname{tr}X,\ s=\operatorname{tr}Y,\ t=\operatorname{tr}(XY)$. In this basis multiplication is polynomial in the three traces. The checker uses only
$$X^2=rX-I,\quad Y^2=sY-I,\quad
YX=(t-rs)I+sX+rY-XY,\quad XYX=tX+Y-sI.$$
The first two are Cayley-Hamilton. For the third expand $XY+(XY)^{-1}=tI$. For the fourth multiply the same identity on the right by $X$. Right multiplication by an inverse uses $X^{-1}=rI-X$ or $Y^{-1}=sI-Y$.

Rotate either identity word and split it as $LR$. The equality of $L$ and $R^{-1}$ gives four polynomial equations by linear independence. Write $P_{n,i,k,j}$ for coordinate $j$ of the difference, with word number $n$, rotation by $i$ places to the left, split after $k$ letters and basis index $j$. Word and basis numbering start at zero. A row
$$n\quad i\quad k\quad j\quad a\quad b\quad c\quad h$$
in the integer certificate contributes $h r^a s^b t^c P_{n,i,k,j}$. Adding all 380 contributions from 54 equations gives **the constant polynomial 1 over the integers**. The checker recomputes every term and checks every coefficient. The equations cannot vanish together in any characteristic.

It follows that the image is triangular after conjugation, hence metabelian. It kills $J''$. By $J_{\mathrm{ab}}=C_{19}$ and $(J')_{\mathrm{ab}}=C_{11}^3$, the index of $J''$ is $19\cdot 11^3=25,289$. The known metabelian quotient of that order therefore accounts for every such image.

[Discovery files and reproduction notes](search/characters/README.md) include the signed-word search and the integral row-reduction program. No conclusion about the order of $J$ follows from the representation restriction alone.
