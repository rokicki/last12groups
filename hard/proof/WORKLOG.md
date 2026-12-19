# Research log

This is a summary of methods, outcomes and failed approaches. Each linked argument specifies what is proved. Search programs are preserved separately from the final checks. The [earlier status page](../status12.html) predates the infinitude proofs below.

## 18 December 2026

### The two infinite groups

The decisive change in the diagram argument was to suppress vertices of degree two and keep the two faces incident to each resulting arc. In class 12 the index-24 cover gives square faces. Eleven signed-up-to-reversal arc types suffice for the [integer proof](class12.md). Adding a boundary row gives infinite order for $cb^2$ and $cb^3$ in the [census letters](class12proof.md).

In class 21 the analogous pentagon complex has Euler characteristic one. The first local weights fell short of the required bound 2. Extra terms depending on four neighboring slots of a double arc brought the numerical optimum to 2. Solving 1,215 tight equations gave an exact table. SAT rounding reduced the scale to eight. The [weight search](search/README.md) records this sequence and the [proof](class21.md) explains the checks.

The [Lean project](../../lean/README.md) proves infinitude for both exact presentations and injectivity of the two power sequences in class 12. The class 21 proof uses a separate combinatorial consistency argument. The checked data regenerate exactly from the Python tables. Additional boundary arguments give explicit free products in [class 12](free12.md) and [class 21](free21.md). Another [class 12 certificate](short12.md) uses a coloring, 2,436 face budgets, 20,083 edge inequalities and 292 terminal starting records. It proves that $b^3,cb^2$ generate $C_2 * \mathbb Z$.

### Class 1

Direct abelianization calculations at large indices exhausted the chosen GAP workspaces. Splitting the known quotient into a solvable and a perfect factor made the computation tractable. The [determinant calculation](search/tensor1/README.md) checks 87 families and the exceptional characteristics, then rechecks an auxiliary kernel with abelianization $C_{19}$. The [full kernel](class1.md) is perfect. This closes the search for additional abelian layers above that quotient.

The [cyclic presentations](search/cyclic1/README.md) led to a balanced presentation with three generators. The [alternative relator search](search/three1/README.md) found a substitution applicable to one or two of the three relations. The [mixed presentations](search/minimal/README.md) fell short numerically. Replacing all three has no proof of equivalence. A different [exact obstruction](search/pattern1/README.md) rules out a family of side charges by a balanced multiset of 139,348 vertex occurrences.

### Class 2

The [shift-kernel presentation](class2.md) reveals a common commutator with square one. The perfect kernel of the map onto the group of order 228 is its normal closure. Two large batches of [coset tests](search/arena/README.md) failed to close. They impose no lower bound on the actual subgroup index.

The [index-four subgroup](class2.md) has a useful two-generator presentation. Completion succeeded on the controls at exponents two and three. For exponent four a [word calculation](euclidean2.md) reduces the closing word from length 34 to 30, then finds an alternative with six alternating pairs in the Euclidean triangle presentation. A direct [checker](check2closing.py) verifies the recurrence, rotations, substitutions, and elimination of the two auxiliary generators.

The [direct image search](search/maps2/README.md) tests maps of the kernel even when they need not extend to the whole group. The first sixteen targets exclude every nonabelian finite simple group below order 10,000.

### Class 5

A search for short roots led to a five-face certificate for a word of order 12. Simplification produced the [short hand proof](class5.md) for $cb^{-1}$ in row 27490. Tests using the larger cyclic subgroup are recorded in [root12](search/root12/README.md). The order of the full group remains open.

The maximal 3-quotient and its central cover give a deficiency obstruction. A [free-by-cyclic presentation](fiber5.md) gives a smaller subgroup presentation and the class-two quotient at index 82,904,796. The calculation combines the 3-tower with [2,080 determinant checks](search/fiber5/README.md) over the other primes. The abelianization at this index is $C_3^{60}$.

### Representations and verification

[Trace computations](search/characters/README.md) led to restrictions on projective representations in dimension two for [class 1](projective1.md), [class 2](projective2.md) and [class 5](projective5.md). In dimension three one [matrix argument](projective3.md) works for classes 1 and 5. [Class 2](projective3class2.md) uses the common commutator.

A fresh enumeration with 16 PyPy workers and eight slices reproduced all 53,700 canonical presentations byte for byte. Both formal proofs built with only the expected three Lean axioms. The exact checkers, the four GAP checks, and the two larger determinant calculations passed. See [verification instructions](../../doc/verification.md).

## 19 December 2026

### Class 1 is infinite

Astra found a [curvature proof](infinite1.md) for row 2882. In the shift kernel with relations $xy^3=z^2$ and its cyclic shifts, a relation between powers of two generators would give a triangulated sphere with at most two exceptional vertices. Two small actions force each exceptional degree to be at least 92.

Paying each vertex of degree four separately ran into configurations with three such vertices around a triangle. Charging the surrounding 16 faces together, and also allowing a 15-face configuration with one higher degree at the center, resolved this obstruction. Three explicit disk replacements exclude the remaining local patterns needed for the calculation.

The [independent checker](search/crown1/README.md) rebuilds the allowed configurations, checks the replacements, and verifies the integer inequalities, including the bound for arbitrarily large degrees. It uses only standard Python and the final table. The passage to a sphere, the geometry of the two patches and the Euler count are given in the written proof.

The same argument proves that the cyclic subgroups of the three generators intersect pairwise trivially. The [embedding](sheets.md) gives the corresponding result for $F^{1/5}(3)$.
