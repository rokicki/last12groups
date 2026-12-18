# Lean proof of infinitude for classes 12 and 21

**Class 12.** The presentation is [census entry 27477](../results/class12.txt#L27477), with generators $a,b,c$ and relators $aaa,abb,acbccc$. Both $cb^2$ and $cb^3$ have infinite order. See [the mathematical outline](../hard/proof/class12proof.md).

**Class 21.** The presentation is [census entry 3758](../results/class12.txt#L3758), with generators $a,b$ and relators `aaaa`, `ababABBB`. Capitals denote inverse letters. The theorem [Class21.Census.infinite](Class21/Presentation.lean) states that no finite list exhausts the quotient of signed words by these relations and free cancellation. See [the mathematical argument](../hard/proof/class21.md) and [the Lean guide for class 21](#class-21-proof-guide).

## Verification

From the root of this checkout run

```sh
cd lean
lake build
```

This directory is a standalone Lean 4.36.0 package. It needs the standard library included with the Lean toolchain. There is no Mathlib checkout or external data dependency. Use `lake clean && lake build` for a complete rebuild.

[Class12.lean](Class12.lean) prints the axiom dependencies of three theorems. [Class21.lean](Class21.lean) prints the dependencies of two more. All five reports should contain only `propext`, `Classical.choice` and `Quot.sound`. Every finite table check uses kernel reduction. No external program needs to run after the build.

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
