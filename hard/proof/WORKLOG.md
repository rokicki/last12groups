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

A search for short roots led to a five-face certificate for a word of order 12. Simplification produced the [short hand proof](class5.md) for $cb^{-1}$ in row 27490. Tests using the larger cyclic subgroup are recorded in [root12](search/root12/README.md). At this stage the order of the full group was open.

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

### Class 5 is infinite

Astra proved [infinitude](infinite5.md) of the four presentations in rows 2895, 27490, 34884 and 34888. In the kernel of the three-cycle shift, with defining equations $x^2 y^3=z$ and its rotations, the three generators have infinite order and their cyclic subgroups have pairwise trivial intersection.

The class 1 argument suggested looking at the whole family of cyclic equations. In class 5 a small affine image permits minimization with nonzero totals and no protected edge. It also separates all 24 vertices of a particular 44-face sphere. Matching a tree of 23 faces gives a reduction even if the matched region has holes.

A numerical search suggested prices for edges, triangles and adjacent pairs of triangles. An independent implementation caught an error in pairing repeated internal edge codes. Pairing by position and solving again fixed 42 violations. The [verifier](search/crown5/README.md) checks the final prices entirely in integers, including local changes and the bound for all degrees. The checked tables are plain ASCII. Replaying the saved three census passes with the new hard cases reproduced every row. Class 2 at line 2884 remains open.

### Lean proofs for classes 1 and 5

Astra formalized the [class 1](../../lean/Last12/Class1.lean) and
[class 5](../../lean/Last12/Class5.lean) arguments starting at the exact
census relators. All five rows have explicit witnesses of infinite order.
The [cyclic presentations](../../lean/Last12/Cyclic.lean) also satisfy
the full two-power theorem with arbitrary integer exponents.

The [proof guide](../../lean/triangles.md) gives the construction and
the finite checks. The disk programs are checked by kernel reduction.
The reports for the final theorems additionally include five uses of
`native_decide` in class 1 and six in class 5. The existing Python
verifiers are independent. All 27 generated inputs for the two proofs
reproduce byte for byte. The seven resolved presentations have theorem
names in [the index](../../results/five.tsv). The classification and
method codes are unchanged.
