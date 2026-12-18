# Direct simple-image tests on the perfect subgroup in class 2

The group tested here is $D=F'$ in [class2.md](../../class2.md). A search on the whole group need not see every quotient of $D$. For $k=4$ the first [unaccelerated](lgdcheck), [extended](lgdcheck2), [shift-reduced](lquick) and [bitset](lfast) runs together found no nontrivial map to any nonabelian finite simple group of order below 10,000. The latter two logs each cover all sixteen targets.

## What is checked

For $F=\langle x,y,z\mid xy^k=z,\ yz^k=x,\ zx^k=y\rangle$ let $w=[x,y]$ and $c_i=x^i w x^{-i}$. [dslcontrols.g](dslcontrols.g) checks that $c_0,\ldots,c_7$ generate a subgroup of index $k(k^2+3)$. This agrees with the determinant of the abelian relations. All eight generators are commutators, so the subgroup is exactly $D$. The saved data for [k=2](dsl2_k2.txt), [k=3](dsl2_k3.txt) and [k=4](dsl2_k4.txt) use the GAP rewriting table.

After the two counts come definitions of the secondary generators as signed words in preceding ones. The next eight rows identify the primary generators with their rewrites. The remaining rows rewrite each of the three defining relations at each coset. The final test evaluates all these rows. Empty words are legitimate. A short expanded subset is used for early rejection.

The program assigns the $c_i$ elements with square 1, including the identity. It keeps only tuples with
$$P_i=c_i c_{i+1}\cdots c_{i+k-1},\qquad P_i^2=1,\qquad (P_i P_{i+1}\cdots P_{i+k-1})^2=1$$
whenever all the required letters have been assigned. The first condition follows from $P_0=z^{-1}wz$. To see the second, conjugation by $z^{-1}$ sends $x$ to $P_0x$ and $c_i$ to $H_iP_iH_i^{-1}$ with $H_i=P_0\cdots P_{i-1}$. Multiplying $k$ successive images gives a conjugate of the reversed product of those $P_i$, which is the inverse of their product.

The target files specify right multiplication by each generator. The C++ code fills out the opposite multiplication table and checks every generator transition. Inversion identifies this opposite group with the requested target. Simultaneous conjugation is removed one coordinate at a time using the stabilizer of the preceding coordinates.

For $k=4$ only, [dquick.cpp](dquick.cpp) and [dfast.cpp](dfast.cpp) also use perfectness. Any nontrivial image is nonabelian, so some two $c_i$ have noncommuting images. Choose a pair of least positive separation $h$, which is at most seven since eight consecutive elements generate. Precompose by a shift to put this pair at $0,h$. Pairs closer than $h$ must commute. In particular each intermediate element commutes with both endpoints, so cannot equal the first or have all its commuting involutions pairwise commuting. This leaves a representative of every possible nontrivial map up to shift and conjugacy. The reported zero is an exclusion. A positive count from this version would need interpretation because of the shift choice.

## Reproduction

Use a disposable copy of this directory with GAP 4.13.0 and a C++17 compiler. Keep C++ assertions enabled. The following uses four worker threads per invocation. GAP's list of target groups can be checked with [dlists.g](dlists.g).

~~~sh
gap -q -T -r -b -A dslcontrols.g
gap -q -T -r -b -A dtargets.g
gap -q -T -r -b -A targetsextra.g
c++ -O3 -std=c++17 -pthread dcheck.cpp -o dcheck
c++ -O3 -std=c++17 -pthread dfast.cpp -o dfast
./dcheck 2 4 a5 l7
./dcheck 3 4 a5 l7 l13
./dfast 4 4 a5 l7 a6 l8 l11 l13 l17 a7 l19 l16 p3 s6048 l23 l25 s7920 l27
~~~

The controls have 316 and 736 maps for $k=2$, then 16, 22 and 26,300 for $k=3$. These counts include the trivial map. [lgct13](lgct13) records the last control. Each larger run should report `noncommuting_representatives 0`. For large groups the multiplication table alone uses $2|S|^2$ bytes. Separate processes duplicate it. When splitting one target across processes, set `DPARTS` to the number of parts and run `DPART` from zero to one less than that number. Include all parts before drawing conclusions.
