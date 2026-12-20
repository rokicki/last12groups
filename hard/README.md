# The 65 hard cases

After three passes of the census classifier, 65 of 53,700 length-12 presentations were undecided. [hard.txt](hard.txt) gives one row for each of those 65 in the same format and order as [the full ledger](../results/class12.txt). Sixteen were subsequently proved finite and 48 infinite. Only row 2884 remains open.

The [historical report](../doc/hard12.md) lists the original reductions, 30 numbered classes, and decisions reached before the proofs for classes 1, 5, 12 and 21. The two-generator forms in [left.txt](left.txt) use capitals for inverse letters. The line number is the class number. The older [open.txt](open.txt) is an intermediate list of 17 candidates. For the current status use the [eight-row index](../results/five.tsv).

## The last five classes

| Class | Two-generator form from left.txt | Status | Main references |
|---:|---|---|---|
| 1 | `AAA ABABBBAbb` | Infinite | [Curvature proof](proof/infinite1.md), [Lean](../lean/Last12/Class1.lean), [integer certificate](proof/search/crown1/README.md), [large quotient and perfect kernel](proof/class1.md) |
| 2 | `AAA ABABBBBAb` | Open | [Shift kernel and index-four subgroup](proof/class2.md) |
| 5 | `AAA ABAbbAbbb` | Infinite | [Curvature proof](proof/infinite5.md), [Lean](../lean/Last12/Class5.lean), [integer certificate](proof/search/crown5/README.md), [torsion and deficiency](proof/class5.md), [equivalent rows](../doc/census.md#class-5) |
| 12 | `AAA ABBBBABBBaB` | Infinite | [Infinite-order witnesses](proof/class12proof.md), [Lean](../lean/Class12/Presentation.lean) |
| 21 | `AAAA ABABabbb` | Infinite | [Pentagon argument](proof/class21.md), [Lean](../lean/Class21/Presentation.lean) |

The [proof guide](proof/README.md) separates the mathematical results from search programs and limited computations. The [historical HTML snapshot](status12.html) gives details of early quotient and coset searches. Its statuses date from 17 December 2026.

## Permutations and letter conventions

The generators `a,b` of [Q.g](class1_quotient/Q.g) satisfy the **lowercase census presentation** for class 1. From `hard/class1_quotient` run `gap -q -T -r -b -A check.g`. The smaller pair in [perm_1.g](perm/perm_1.g) uses `AAA ABABBBAbb`, so invert both generators to get the census pair.

In [perm_12p2.g](perm/perm_12p2.g), the names `a,b` mean $u,v$ in the [class 12 explanation](proof/class12proof.md). The census triple is $(u,v^{-1}u^{-1}v^{-3},v)$. [quotient12.g](proof/quotient12.g) checks the three relations and some finite quotients.
