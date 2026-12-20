# Reproducing the results

Run the commands from the root of `last12groups` unless a section specifies another directory. All checks use local files. A first Lean build may install the version pinned in [lean-toolchain](../lean/lean-toolchain).

## Quick checks

~~~sh
python3 -B src/ledger.py
python3 -B src/verify.py
lean/verify.sh
~~~

The first command checks the hashes of the original files, the correspondence of all 53,700 rows, both totals and the seven-row change. For the five rows of classes 1 and 5 it checks the [literal Lean relators](../lean/Crown/Census.lean) against the archived presentations. It also verifies the [hard-case list](../hard/hard.txt), the [index](../results/five.tsv) and the [results summary](../results/summary.md). To regenerate those four outputs, including the full current ledger, use `python3 -B src/ledger.py --write`.

The second command includes the first. It runs the standard-library Python checks, including the integer certificates for [class 1](../hard/proof/search/crown1/README.md) and [class 5](../hard/proof/search/crown5/README.md), the exact weight certificates, the class 5 substitutions and the class 2 closing relation. Use Python 3.9 or newer and leave assertions enabled. The class 5 calculation used about 2.4 GB on CPython 3.15 and 3.2 GB on PyPy 3.10. These programs check specified finite parts of the arguments. The surrounding mathematical arguments are in [hard/proof](../hard/proof/README.md).

The third command builds all four proofs using Lean 4.36.0 and its standard library. Keep the repository layout intact. The class 5 proof reads [prices.txt](../hard/proof/search/crown5/prices.txt) at build time. From `lean/` use `lake clean && lake build` for a fresh build. The disk and price checks take several minutes. See [the Lean guide](../lean/README.md) for the theorem statements and the trust placed in the native compiler.

## Optional checks

~~~sh
GAP=/path/to/gap python3 -B src/verify.py --lean --sympy --tables --gap
~~~

Each option can be used independently.

| Option | Dependencies and coverage |
|---|---|
| `--lean` | Runs `lake build` and checks eleven named axiom lists. Both missing and unexpected dependencies fail the check. |
| `--sympy` | Uses SymPy to check the matrix identities for the three-dimensional arguments. |
| `--tables` | Regenerates 27 files for classes 1 and 5 in temporary storage, plus three for classes 12 and 21. Compares them byte for byte. NumPy and SciPy are needed for the class 21 data. |
| `--gap` | Uses GAP and ANUPQ for the class 1 quotient, class 2 kernel, class 5 tower and class 12 quotients. The class 2 check also uses ACE if installed. |

The checks were tested with Python 3.12 and GAP 4.13.0. The two larger calculations have separate guides because they also require a C++17 compiler, FLINT and GMP.

* [Class 1](../hard/proof/search/tensor1/README.md) checks all 87 families of determinants, the remaining finite-field ranks and the auxiliary kernel with abelianization $C_{19}$.
* [Class 5](../hard/proof/search/fiber5/README.md) checks all 2,080 cases in the calculation of $(K_2)_{\mathrm{ab}}$, including the class-two quotient coordinates.

## Regenerate the census

The enumeration is pure Python. The two trailing arguments are worker count and slices per shape. PyPy is usually faster.

~~~sh
mkdir -p scratch
python3 -B src/enumerate.py 12 8 8 > scratch/pres12.txt
cmp scratch/pres12.txt data/pres12.txt
~~~

The reference run gave 5,338,669 raw candidates and 53,700 canonical presentations. The [census conventions](census.md) describe the reductions.

## Replay the GAP classification

The [GAP classifier](../src/classify.g) is the one in [last11group](https://github.com/rokicki/last11group/tree/f53c164c650095cf4370b5722b9442c0b26d6838/src). The driver adds the third pass used for length 12. A full replay is substantially more expensive than checking the stored ledger. In particular the final coset tables can require tens of GiB per worker. Choose concurrency to fit the machine. `RC_MEM` supplies GAP's `-o` workspace setting and is not a hard process memory limit.

~~~sh
GAP=/path/to/gap python3 -B src/pipeline.py 12 4 --deep-jobs 1
~~~

By default this uses the saved enumeration. Add `--enumerate` to regenerate it and compare. The first worker count applies to passes 1 and 2. The final pass uses one worker by default.

| Pass | Coset limit | Low-index limit | Newly finite | Newly infinite | Left |
|---|---:|---:|---:|---:|---:|
| 1 | 100,000 | 6 | 32,999 | 20,564 | 137 |
| 2 | 4,000,000 | 10 | 11 | 51 | 75 |
| 3 | 200,000,000 | 12 | 5 | 5 | 65 |

The driver saves the three intermediate files as `p1.txt`, `p2.txt` and `p3.txt` under `results/_replay/`. It applies [hard/hard.txt](../hard/hard.txt) only to remaining undecided rows and writes `class12-replayed.txt` there. Use `--work PATH` for another directory and `--from-passes` to check an existing set of three pass files without rerunning GAP. The comparison reports differences in metadata separately because structure descriptions or subgroup choices can vary with GAP versions.

The 65 follow-up rows are inputs to this replay. The [historical report](hard12.md) explains the earlier resolutions and identifies which evidence came from the original working files. The [four Lean proofs](../lean/README.md) establish all seven later changes independently of GAP.
