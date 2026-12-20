# Lean proofs of infinitude for classes 1, 5, 12 and 21

**Class 1.** [Last12.Class1.infinite](Last12/Class1.lean) proves infinitude directly for row 2882, `aaa ababbbaBB`. The companion theorem `distinct_powers` proves that the natural powers of $b$ are all distinct. See the [class 1 proof](../hard/proof/infinite1.md).

**Class 5.** [Last12.Class5.infinite](Last12/Class5.lean) proves the conjunction of four infinitude statements. Its companion `distinct_powers` supplies a witness on each of the [literal census rows](Crown/Census.lean).

| Row | Relators | Generator of infinite order |
|---:|---|---|
| [2895](../results/class12.txt#L2895) | `aaa abaBBaBBB` | $b$ |
| [27490](../results/class12.txt#L27490) | `aaa abb acBCCC` | $c$ |
| [34884](../results/class12.txt#L34884) | `aaa abbc aBCbC` | $b$ |
| [34888](../results/class12.txt#L34888) | `aaa abbc aBCCb` | $b$ |

In both classes, [Crown.Census](Crown/Census.lean) forms the quotient of signed words by free cancellation and the listed relators. The proposition `Infinite` means no finite list exhausts that quotient. Each group with two generators has only four signed letters.

**The two-power theorem.** For each of the cyclic presentations below, impose the given equation and its two cyclic shifts. The theorems `Last12.Class1.two_powers` and `Last12.Class5.two_powers` use the [three-generator word quotients](Last12/Cyclic.lean).

| Class | Equation |
|---:|---|
| [1](../hard/proof/infinite1.md) | $xy^3=z^2$ |
| [5](../hard/proof/infinite5.md) | $x^2y^3=z$ |

If $i,j$ are different generator names and $r,s$ are integers, then
$$
i^r j^s=1\quad\Longrightarrow\quad r=s=0.
$$
This gives infinite order and pairwise trivial intersection of the three cyclic subgroups. The [guide to the triangular proofs](triangles.md) follows the diagram construction, disk replacements, curvature bounds and deduction from Euler's formula.

**Class 12.** The presentation is [census entry 27477](../results/class12.txt#L27477), with generators $a,b,c$ and relators $aaa,abb,acbccc$. Both $cb^2$ and $cb^3$ have infinite order. See [the mathematical outline](../hard/proof/class12proof.md).

**Class 21.** The presentation is [census entry 3758](../results/class12.txt#L3758), with generators $a,b$ and relators `aaaa`, `ababABBB`. Capitals denote inverse letters. The theorem [Class21.Census.infinite](Class21/Presentation.lean) states that no finite list exhausts the quotient of signed words by these relations and free cancellation. See [the mathematical argument](../hard/proof/class21.md) and [the Lean guide for class 21](#class-21-proof-guide).

## Verification

From the root of this checkout run

```sh
cd lean
lake build
```

Lean 4.36.0 and its standard library suffice. Keep the checkout together. Lean reads the [local integer inputs](cert/) and the [class 5 prices](../hard/proof/search/crown5/prices.txt) at build time. The build does not invoke Python, a solver or Mathlib. A clean build can take several minutes. Run `lake clean` first to force a complete rebuild. To select individual proofs, use `lake build Last12.Class1`, `lake build Last12.Class5`, `lake build Class12` or `lake build Class21`.

### What the axiom reports mean

[Class12.lean](Class12.lean) prints reports for three theorems and [Class21.lean](Class21.lean) for two. All five use only `propext`, `Classical.choice` and `Quot.sound`. Every finite check in those proofs uses kernel reduction.

For [class 1](Last12/Class1.lean) and [class 5](Last12/Class5.lean), `#print axioms` reports those three axioms and the following uses of `native_decide`. These checks trust Lean's compiler and runtime. The theorem statements have no unproved hypotheses. Lean checks the mathematical implications of the tests, the coverage of the local configurations, the arbitrary-degree arguments, and all 66,480 marked and oriented disk records. The disk checks themselves use `decide +kernel`.

| Class | Native checks | Meaning |
|---:|---|---|
| 1 | [plain and four](CrownCheck/Faces.lean), [rim](CrownCheck/Rims.lean), [small](CrownCheck/Small.lean), [high](CrownCheck/High.lean) | Triangle and patch transfers, vertex bounds in every degree |
| 5 | [basis](FiveCheck/Basis.lean), [columns](FiveCheck/Columns.lean), [keys](FiveCheck/Keys.lean), [directory](FiveCheck/Directory.lean), [budget](FiveCheck/Budgets.lean), [links](FiveCheck/RimTest.lean) | Local tables and exclusions, vertex budgets, edge and rim accounting |

Each native verification appears as an axiom such as `plain_table._native.native_decide.ax_1_1`. Every class 1 report for `infinite`, `distinct_powers` and `two_powers` contains exactly the same five additional dependencies. The corresponding class 5 reports contain six. From the repository root, `python3 -B src/verify.py --lean` runs the independent Python checks, builds all four formalizations and checks these eleven reports against explicit lists. The [verification instructions](../doc/verification.md) also explain how to regenerate the data. The correctness of the proofs does not require assuming that any proposed price, exclusion, or list of configurations is correct.

## Class 12 statements to inspect

* [Class12.Census.infinite](Class12/Presentation.lean) says there is no finite list containing every element of the presented group $G$.
* In the same file, `Class12.Census.distinct_powers` proves that the two maps $n\mapsto (cb^2)^n$ and $n\mapsto (cb^3)^n$ are injective on natural numbers. The type $G$ is defined directly as a quotient of words on six letters. The inductive relation `Equal` generates the least congruence containing adjacent inverse cancellation and the three displayed relations. Concatenation descends to the quotient. The file proves associativity, both identity laws, two-sided inverses and the relators.
* [Class12.infinite](Class12/Model.lean) is an independent way to read the result. There exist a type, three bijections $a,b,c$ and a point $o$ such that each census relator fixes every point, and each of the two sequences of powers at $o$ is injective. Actions read left to right so $cb^2$ acts by $z\mapsto b(b(c(z)))$.

## Class 12 proof guide

| File under Class12/ | Role |
|---|---|
| [Basic](Class12/Basic.lean) | Edge labels, positive words, parities and the diagram invariant |
| [Expansion](Class12/Expansion.lean) | The common expansion construction for a hypothetical equality |
| [Fold](Class12/Fold.lean) | Removing opposite copies of one square while preserving integrability |
| [Cycles](Class12/Cycles.lean) | Face rotations and vertex cycles |
| [Euler](Class12/Euler.lean) | Counting binary colorings to prove the Euler lower bound |
| [Weights](Class12/Weights.lean) | Endpoint costs and the budget of each side |
| [Potentials](Class12/Potentials.lean) | Packed distance labels, one hexadecimal digit per state |
| [Distance](Class12/Distance.lean) | Four exhaustive checks on the distance labels |
| [Costs](Class12/Costs.lean) | Chaining those inequalities along arbitrary vertex cycles |
| [Slots](Class12/Slots.lean) | The possible shared runs, derived from the relator |
| [Tags](Class12/Tags.lean) | Realizing the three face shapes and showing both sides of each edge agree on the arc length |
| [Bound](Class12/Bound.lean) | Identifying the residue and summing the costs in two ways |
| [Model](Class12/Model.lean) | Constructing the three bijections and checking the two orbits |
| [Presentation](Class12/Presentation.lean) | Descending the action to the signed word quotient |

### Why the finite check covers unbounded walks

The formal proof keeps every degree-two vertex. In the table, a double arc has original endpoint costs 1 and 3. Give its intermediate vertex costs 3 and 9. The first half gets an extra tag (11 or 12), the second keeps the original tag (5 or 7), and its two sides get six units of budget each. Hence each square always has total budget 12. At a one-step vertex cycle the 3 and 9 give exactly 12.

For longer cycles fix a starting positive corner $r$. A state consists of a tag and a residue modulo six. The two tables $A,B$ give lower bounds on the cost of a nonempty return from a positive or negative state, respectively. The terminal crossing changes positive tag $i$ to negative tag $j$ with cost $T(i,j)$ and relative residue $u$ to $u'=u+d_j-d_i$. The initial crossing changes negative tag $j$ to positive tag $k$ with cost $S(j,k)$ and keeps the residue. The function named `along` already incorporates the two successor tags. Suppressing the starting tag in the notation, Lean verifies

$$
\begin{aligned}
A(i,u)&\le T(i,j)+B(j,u'),\\
B(j,u)&\le S(j,k)+A(k,u),\\
B(j,0)&\le S(j,r),\\
12&\le T(r,j)+S(j,k)+A(k,d_j-d_r).
\end{aligned}
$$

Apply the last inequality to the first pair of crossings and use the other inequalities for the nonempty remainder. There is no bound on the length of the walk. The supplied constants in [Potentials.lean](Class12/Potentials.lean) can optionally be regenerated by running `python3 -B hard/proof/generate_potentials.py` from the workspace root. Their origin is immaterial to soundness since Lean checks the inequalities for every input.

The asphericity argument in [class12.md](../hard/proof/class12.md) is separate. The Lean theorems establish the two witness claims and infinitude.

## Class 21 proof guide

The proof works in the quotient of signed words by the two census relators. It constructs an action of that quotient on the product of a four-point set and a second word quotient $K$. The four pentagons are the relators of $K$. Reading the word $a^i b a^{-(i+1)}$ from level zero acts by the $i$th positive letter of $K$ and returns to level zero. Thus every element of $K$ occurs as the second coordinate of an orbit point.

| File under Class21/ | Role |
|---|---|
| [Presentation](Class21/Presentation.lean) | The census group, action, relators and orbit |
| [Word](Class21/Word.lean) | Insertion histories, charges and common expansions |
| [Kernel](Class21/Kernel.lean) | The pentagons, cancellation pairs, signed letters of $K$ and their lifted paths |
| [Charges](Class21/Charges.lean) | Consistent integer charges contradict finiteness of $K$ |
| [Record](Class21/Record.lean) | Extract two partitions from a closed pair of histories |
| [Cancel](Class21/Cancel.lean) | Reconnect matching faces and preserve the difference of the charges |
| [Raw](Class21/Raw.lean) | Number the face slots, construct oriented edge occurrences and apply the binary Euler inequality |
| [Surface](Class21/Surface.lean) | Eliminate bigons, proving the opposite-edge and vertex identities |
| [Local](Class21/Local.lean) | Determine which slots can meet a degree-two vertex and exclude consecutive ones |
| [Tags](Class21/Tags.lean) | Use the three face shapes, recode compressed arcs and calculate changes of level |
| [Pay](Class21/Pay.lean) | Derive the individual arc and face bounds from finite checks |
| [Vertex](Class21/Vertex.lean) | Prove the bound on a vertex of any degree from potential inequalities |
| [Packed](Class21/Packed.lean) | Verify a comparison of many distances at once by proving the underlying byte arithmetic |
| [Assemble](Class21/Assemble.lean) | Sum the inequalities and rule out any nonzero closed charge |
| [Table](Class21/Table.lean), [Distances](Class21/Distances.lean) | Constants used for the three checks |
| [EdgeCheck](Class21/EdgeCheck.lean), [FaceCheck](Class21/FaceCheck.lean), [VertexCheck](Class21/VertexCheck.lean) | Exhaustive finite checks by kernel reduction |
| [Verified](Class21/Verified.lean) | Close the consistency and infinitude arguments for $K$ |

### Integer charges

Give one particular lifted pentagon a charge of 1. All other lifts and all cancellations have charge zero. A closed pair of insertion histories must have equal charge. Indeed a nonzero difference would survive deletion of matching pairs, producing a nonempty reduced pair. The binary Euler bound in [Class12/Euler.lean](Class12/Euler.lean) implies that its number $v$ of vertex circuits and number $M$ of pentagon corners satisfy $3M<10v$. The local inequalities below force the reverse bound.

Consistency makes the difference of charges independent of the choice of insertion histories. Extend a chosen word representing each element of $K$ by one letter and compare it to the chosen representative of the result. This assigns an integer to each oriented edge. Summing those integers over a hypothetical finite $K$ yields $3z=-1$. [Section 7 of the proof](../hard/proof/class21.md#7-an-alternative-integer-argument-for-infinitude) gives the calculation.

### The inequalities

The negative tag written $\bar i$ in the proof is represented by $13+i$ in Lean. In a table byte, the low nibble is $V$ and the high nibble is $F+3$. For summation, restore each suppressed degree-two vertex and give each of its two corners charge 8 and allocation $8+3$. Each five-corner face now allocates at most 39. Each vertex costs at least 16 and each corner requires three more units of allocation than charge on average. Thus $16v+3M\le 39M/5$, contradicting $3M<10v$.

For the edge inequality the largest possible difference between the endpoint charge and the allocation on its side is taken separately at either end. The maximized indices are independent, so the sum of these two maxima checks all the combinations in the Python version.

For vertex walks a state is a triple of consecutive tags. Each state has a rank from 0 to 127. Choose a least rank $k$ on the vertex under consideration and choose the level of an occurrence of that rank as origin. If $k<127$, every transition $x\to y$ along this circuit satisfies
$$D_k(x,s)\le V(x,y)+D_k(y,s+\delta),$$
where $s$ is relative level and $\delta$ is the specified turn. At a state of rank $k$ with $s=0$ the check also allows an extra 16 on the left. Summing around the circuit cancels the potentials. If $k=127$, the check shows that adjacent tags alternate with cost at least four per step. A one-step circuit is impossible and degree two has already been treated. A three-step circuit cannot alternate between distinct tags. Thus the cost is again at least 16.

The comparison in [Packed.lean](Class21/Packed.lean) uses the low five bits of each byte as a nonnegative distance. Given entries $a,b$ and charge $w\le32$, the byte $128+w+b-a$ is between 0 and 255. Its high bit tests the desired inequality, with no carry between bytes. This is proved by induction, so a single kernel computation verifies many ranks.

The optional script [generate21.py](../hard/proof/generate21.py) regenerates both Lean data files from [weights21.txt](../hard/proof/weights21.txt) with Python, NumPy and SciPy. To generate a separate comparison copy, run the following from the workspace root.

~~~sh
tmpdir=$(mktemp -d)
python3.12 -B hard/proof/generate21.py --out "$tmpdir"
cmp "$tmpdir/Table.lean" lean/Class21/Table.lean
cmp "$tmpdir/Distances.lean" lean/Class21/Distances.lean
~~~

Any change to the data must still satisfy all three independent Lean checks. The Lean package needs no Python environment. The additional results about individual class 21 elements, asphericity and the two free subgroups have separate written proofs.
