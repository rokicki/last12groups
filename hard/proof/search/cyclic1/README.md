# Class 1 search for other cyclic presentations

The canonical notation and the two proven changes of generators are in [class1.md](../../class1.md). For an individual test, [checksl1.py](checksl1.py) uses standard Python and the three small keep files.

## Search space

Take six letters related by conjugation by $t$, with a single defining word and its five translates. This tests presentations respecting the given shift. Write $f_i$ for the net counts and $f(X)=\sum f_i X^i$. The abelianization matrix is circulant. Its determinant in absolute value is
$$|f(1) f(-1)| \cdot |f(\zeta_3)|^2\cdot |f(\zeta_6)|^2.$$
It must equal 19. The action of $t$ on $J_{\mathrm{ab}}$ is 11 modulo 19. For instance $t^{-1} b^2 t= a b^2 a^{-1}$ has coefficient 7 in that abelianization. Thus $f(11)=0\bmod 19$ and the third-root norm is a multiple of 19 since $11^2+11+1=0\bmod19$. That norm must be 19, and the remaining three factors must be 1. Invert the relator if necessary to have $f(1)=1$. Parseval now gives $\sum f_i^2=(1+1+38+2)/6=7$. The tiny exhaustive check in checksl1.py gives $(-1,0,1,-1,0,2)$ up to shift.

The code represents $x_i$ by $i$ and its inverse by $-1-i$. At lengths 5, 7 and 9 add zero, one and two cancelling pairs in all possible ways. Keep freely and cyclically reduced words up to rotation. This accounts for the search space after fixing the coefficient vector.

## Quotient and homology screens

[group1.py](group1.py) reads the supplied permutations. In each of $A,B$ it enumerates images of the three squares and their inverses on base points of the permutation action. The orders of the factors, distinct base tuples, order of the shift and the generator multiplications are checked. In the resulting arrays $M[j,i]$ is the product of $i$ with $j$, $Y[k,i]$ conjugates by $t^k$ and $Y[-1-k,i]$ inverts that element. [generate1.cpp](generate1.cpp) finds the subgroup orders for every orbit of six elements and tests the word equations. There are 3,990 and 2,124 choices up to shift generating $A,B$. Generation in each factor suffices for generation of the product because $A$ is solvable and $B$ is perfect.

For each word with images in both factors, [ab1.cpp](ab1.cpp) uses the 19-sheeted cover by $x_i\mapsto 11^i$, kills 18 spanning-tree edges and takes the Hermite form of the resulting integer matrix. A match needs abelianization order $11^3$. The original has five generating orbits in $A$ and one in $B$. An isomorphism respecting the shift must preserve both counts. On these survivors, [sub1.py](sub1.py) and [sub1.cpp](sub1.cpp) compute the abelianization orders for the preimages of three particular subgroups of $B$ with indices 7, 42 and 70. The three orders for the original are 19, 57 and 152. The orbit test was added after an initial trial stopped at the first length-nine case with multiple $B$ orbits.

| Screen applied cumulatively | 5 | 7 | 9 |
|---|---:|---:|---:|
| Reduced words | 12 | 720 | 50,760 |
| $A$ | 8 | 312 | 23,510 |
| $A$ and $B$ | 4 | 46 | 2,894 |
| Index 19 | 4 | 10 | 108 |
| Orbit counts | 4 | 10 | 90 |
| Index 7 | 4 | 6 | 32 |
| Index 42 | 4 | 6 | 28 |
| Index 70 | 4 | 6 | 14 |
| Eight explicit projective exclusions | 4 | 4 | 8 |

The three keep files record the survivors through index 70. Each row consists of the zero-based line number from the both-factors file, the word, the two orbit counts, and the first element indices in the two multiplication tables. Successful screening is not a group isomorphism.

## Projective exclusions and exact variants

[slfilter.cpp](slfilter.cpp) searches the projective matrices
$$t=\operatorname{diag}(s,1),\quad x=\begin{pmatrix}u&1\\uv-1&v\end{pmatrix},\qquad s^6=1.$$
The small checker verifies the eight exclusions by multiplication. Their images of $x$ have orders not dividing 19. Since $f(1)=1$, $x$ belongs to the commutator subgroup. [The fixed-line theorem](../../class1.md) excludes even an abstract isomorphism of the full groups. In particular length-nine IDs 2200 and 2289 have six or more pieces in every factorization of a relator but fail this test over $\mathbb F_7$.

At length five, IDs 0 and 3 are respectively the $y$ and $x$ forms of class 1. The short substitutions are proved algebraically in class1.md. [words1.py](words1.py) searches for other substitutions matching both quotient factors and tests cyclic reductions by more than half of a defining word. A failed reduction is inconclusive. At length nine ID 1164 has a relator that holds in the length-five ID 0 group, so the longer presentation maps onto the shorter one. The opposite implication would be needed for an infinitude proof.

## Running the screens

Use a scratch directory with around 2 GB free for the two multiplication tables. Put the absolute path of the supplied Q.g into Q. The Mac commands below use NumPy, FLINT and GMP. The optional geometry experiments also use SciPy and the sources from the parent directory. The three supplied keep files and logsub1 give the last stage without rebuilding the large tables.

~~~sh
python3 -B checksl1.py
c++ -std=c++17 -O3 -fPIC -shared generate1.cpp -o generate1.so
python3.12 -B group1.py "$Q"
python3.12 -B find1.py 5 7 9
c++ -std=c++17 -O3 -I/opt/homebrew/include -L/opt/homebrew/lib ab1.cpp -lflint -lgmp -o ab1
for n in 5 7 9
do
  ./ab1 "$n" 8 < "hits1_$n.txt" > "ab1$n.txt"
done
c++ -std=c++17 -O3 -fPIC -shared -I/opt/homebrew/include -L/opt/homebrew/lib sub1.cpp -lflint -lgmp -o sub1.so
python3.12 -B sub1.py
python3.12 -B shapes1.py
c++ -std=c++17 -O3 slfilter.cpp -o slfilter
for n in 5 7 9
do
  cut -d " " -f2-$((n+1)) "keep${n}216.txt"
done > sltest.txt
./slfilter 373 10 < sltest.txt
~~~

In [altgen1.py](altgen1.py) the letter change $b\mapsto ba^g$ adds $g$ after a positive $b$ and subtracts $g$ before a negative one. An initial attempt incorrectly assigned the whole correction to the previous letter. All the algebraic screens work on the signed words themselves.

[Piece weights](piece1.py) retain the two incident piece lengths at each corner. The allowed pieces end at two labels with compatible orientations and a noncancelling gluing. Longest-path potentials enforce a face bound for each choice at one distinguished side. The vertex bounds use shortest walks as in the [parent search](../README.md). These are numerical tests. The threshold 2 was reached on 9/77, 9/1164 and 9/2200. The original and square presentations gave 1.92. The presentations from [multi1.py](multi1.py) replace two shifted relations by triangle relations and eliminate two generators, as justified in class1.md. Its arguments are the omitted odd index, the even elimination index divided by two, and the odd offset from the omitted odd index divided by two, all taken modulo the respective cycles.

~~~sh
c++ -std=c++17 -O3 -fPIC -shared ../cyc.cpp -o cyc.so
export PYTHONPATH="$PWD/.."
python3.12 -B -u piece1.py s o 5 1 2 12 21 L_7_9 L_9_1164 L_9_77 L_9_2200
python3.12 -B -u multi1.py 100 300 111 322 311 102 120 112 121 122 101 110 301 302 312 320
~~~
