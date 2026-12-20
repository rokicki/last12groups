# The length-12 census

One line is one presentation. A generator is a lowercase letter and its inverse is the corresponding uppercase letter. For example, row 27477, `aaa abb acbccc`, means
$$\langle a,b,c\mid a^3,\ ab^2,\ acbc^3\rangle.$$
The total length is $3+3+6=12$. Row numbers are one-based and agree across the three full files.

| File | Contents |
|---|---|
| [pres12.txt](../data/pres12.txt) | All 53,700 canonical presentations in census order |
| [class12.txt](../results/class12.txt) | Current six-column ledger, including seven rows with [Lean proofs](../lean/README.md) |
| [class12-original.txt](class12-original.txt) | Original six-column ledger with the eight previously undecided rows |
| [five.tsv](../results/five.tsv) | All eight rows with stable class numbers, two-generator forms, current verdicts, research notes and theorem names |

| Stage | Finite | Infinite | Undecided |
|---|---:|---:|---:|
| Three standard passes | 33,015 | 20,620 | 65 |
| Historical ledger | 33,031 | 20,661 | 8 |
| Current ledger | 33,031 | 20,668 | 1 |

The three standard passes and the subsequent treatment of the 65 cases are described in the [historical report](hard12.md). See the [verification guide](verification.md) to reproduce the enumeration or to verify the current ledger against its archived inputs.

## What is counted

The [enumerator](../src/enumerate.py) identifies permutations and inversions of generators, reorderings of relators, and independent cyclic permutations and inversions of the individual relators. It compares generator count, then the ordered relator lengths, then words in the letter order $a,A,b,B,\ldots$.

The census applies seven reductions. Each discards cases that shorten, are immediately infinite, or split into smaller cases.

1. Cyclically reduce every relator.
2. Omit repeated relators up to cyclic permutation and inversion.
3. Eliminate length-one relators and their generators.
4. Eliminate length-two relators using two distinct generators.
5. Eliminate a generator occurring exactly once.
6. Omit cases with fewer relators than generators. Their abelianization has positive rank.
7. Omit disconnected presentations. They are free products and hence infinite if at least two factors are nontrivial. Otherwise the group has a shorter presentation.

The enumeration imposes these tests before retaining a row. It does not classify up to arbitrary Tietze transformations or group isomorphism.

## Ledger fields

The delimiter is ` | ` with a space on either side of the vertical bar. There is no header in the full ledgers. The fields are presentation, verdict, order, GAP small-group identifier, structure description and method. Dashes mark inapplicable information, and some finite groups have unknown identifiers or structure.

| Method | Interpretation |
|---|---|
| `TC` | Coset enumeration |
| `AB` | Infinite abelianization |
| `DS`, `LIS`, `LIS-D` | Infinite abelianization in a derived subgroup, low-index subgroup, or its derived subgroup |
| `EQ` | Equivalent presentation |
| `KBX` | Knuth-Bendix completion |
| `GH`, `WT`, `SC` | Gilbert-Howie family, weight test, or small cancellation |
| `CURV` | Curvature argument with an integer certificate for [class 1](../hard/proof/infinite1.md) or [class 5](../hard/proof/infinite5.md), subsequently [formalized in Lean](../lean/triangles.md) |
| `LEAN` | Original Lean proofs for classes 12 and 21 |
| `OPEN` | Finiteness is unresolved |

## The eight rows

| Row | Class | Presentation | Current status |
|---:|---:|---|---|
| 2882 | [1](../hard/proof/infinite1.md) | `aaa ababbbaBB` | Infinite |
| 2884 | [2](../hard/proof/class2.md) | `aaa ababbbbaB` | Open |
| 2895 | [5](../hard/proof/infinite5.md) | `aaa abaBBaBBB` | Infinite |
| 3758 | [21](../hard/proof/class21.md) | `aaaa ababABBB` | Infinite |
| 27477 | [12](../hard/proof/class12proof.md) | `aaa abb acbccc` | Infinite |
| 27490 | [5](../hard/proof/infinite5.md) | `aaa abb acBCCC` | Infinite |
| 34884 | [5](../hard/proof/infinite5.md) | `aaa abbc aBCbC` | Infinite |
| 34888 | [5](../hard/proof/infinite5.md) | `aaa abbc aBCCb` | Infinite |

### Class 5

Take row 2895 as the reference. Rows 34884 and 34888 both include `abbc`, so substitute $c=b^{-2}a^{-1}$. Their final relators become $ab^{-1}ab^3ab^2$ and $ab^{-1}ab^2ab^3$ respectively. For the first, invert $a$, invert the whole relator and rotate it. For the second, invert $b$. Both give `abaBBaBBB`.

For row 27490 put $t=b^{-1}$ and $x=c^{-1}$, so $a=t^2$. The presentation becomes
$$\langle t,x\mid t^6,\ x^3t^2x^{-1}t\rangle.$$
Set $h=x^2t$ and $k=x^{-1}t$. The last relation gives $h=k^{-1}t^{-2}k$, so $h^3=1$ is equivalent to $t^6=1$. Now $t=x^{-2}h$ turns the other relation into $hxhx^{-2}hx^{-3}=1$ up to cyclic rotation. This is exactly row 2895 with $(a,b)=(h,x)$. The [word checker](../hard/proof/check5forms.py) checks these substitutions and the [class 12 change of variables](../hard/proof/class12proof.md).
