# Class 2 experiments

The algebraic reductions are in [class2.md](../../class2.md). These are research scripts. No infinitude or finiteness certificate has been obtained from them. The files use the same Python and GAP installations as the parent directory. For programs that import high.py, run from the parent directory containing cyc.so and set PYTHONPATH to include the parent. The final commands below assume a shell in this directory.

~~~sh
python3.12 -B triangle.py
python3.12 -B torus.py
python3.12 -B grid.py
python3.12 -B gridlin.py
python3.12 -B torbrute.py 26
gap -q -T -r -b -A six.g
python3.12 -B roots2.py
python3.12 -B gauge.py 21
python3.12 -B tree.py 26
cd ..
c++ -std=c++17 -O3 -fPIC -shared cyc.cpp -o cyc.so
PYTHONPATH="$PWD" python3.12 -B triangle2/gauge.py 21
PYTHONPATH="$PWD" python3.12 -B -u triangle2/llp.py 8291,1 8186,4 3214,2
~~~

In torus.py the order-three generators $p,q$ of the two-generator presentation are temporarily named $a,b$. For the kernel of $p,q\mapsto1$ modulo 3, use $x=qp^{-1}$, $y=pxp^{-1}$, $z=y^{-1}x^{-1}$. Conjugation by $p$ cycles $x,y,z$. Then $T=y$. The word $d=(pq)^3$ becomes $yxYX$ and $B=(pqpq^{-1})^3$ becomes $yxyxYYXX$. The last long relation translates into $R$ and its two rotations. The displacement vectors are $(3,-2),(2,5),(-5,-3)$. Modulo this sublattice the residue of $(i,j)$ is $i+11j$ modulo 19. The first two power relations become $d^2,B^2$ and their rotations, each rotation conjugate to the original. The group is a quotient of a torus group with an order-two cone point.

grid.py explores reductions modulo the two power relations. gridlin.py tests the possible parities of enclosed unit squares. torbrute.py tries to combine representatives of all three displaced relations to obtain shorter relations. six.g examines the alternate variables $r_i=T^{-1}a_i$. The test with one cubic relation omitted gives the wrong abelianization.

The early pair-only model runpoly.py is retained as a failed experiment. **Do not use its numerical results to claim a curvature proof.** It represents every transition between two cyclic factors by a direct edge and omits the extra relations needed to make those edges form a tree. An empty central vertex of degree at least three is then lost. In tree.py a fixed tree on the cyclic factors is chosen and the missing intermediate corners are inserted, carrying exponent zero. local.py represents a shared run by its two final corner labels and its length. llp.py uses dynamic programming on each face and shortest walks with residues at each vertex. The LP numbers are search results only.
