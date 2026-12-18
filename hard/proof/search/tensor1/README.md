# Reproducing the class 1 computation

The mathematical argument is in [class1.md](../../class1.md). The only group data read from the handover are the two permutations in [Q.g](../../../class1_quotient/Q.g).

## Full run

From this directory, on the machine used for the computation, run

```sh
GAP="$HOME/gapcompile3/gap-4.13.0/gap" PYTHON=python3.12 sh run1.sh
```

The run takes about 85 seconds. It uses GAP 4.13.0, Python 3.12 with NumPy, C++17 and FLINT with GMP. Set `PREFIX` to the prefix for the C headers and libraries if it differs from `/opt/homebrew`. The default commands are `gap`, `python3` and `c++`. Leave Python assertions enabled. Set `KEEP=1` to retain the printed temporary tree. All scripts are run in the subtree `hard/proof/search/tensor1` there.

The determinant sweep prints `PASS all 87 families`. The final line should be `PASS smaller kernel, abelianization C19`. The file `field1/norms.json` in the temporary tree gives the case number, zero-based character indices, integer norms and gcd after removing powers of the elementary abelian prime. [expected1.json](expected1.json) is the result here. The residue tests at the end certify the remaining primes.

The implementation uses the specific presentation and ordering produced by the GAP run. A change in GAP version, character ordering, coordinate choices or presentation simplification can change the norms. In that situation check the two sets of chosen rows and the list of remaining primes. Assertions enforce the trace bounds, number of primes, integer divisions and full row ranks.

## What is checked

* [q1.g](q1.g) and [J1.g](J1.g) check the orders, actions, three squares and abelianizations. [a1.g](a1.g) writes the coordinates and conjugation matrices for the solvable factor.
* [setup1.g](setup1.g) changes the perfect factor to a faithful action of degree 720. [fourier1.g](fourier1.g) writes its Cayley graph, class numbers, characters, a search for multiplicity-one restrictions and the action of Galois automorphisms. [dixon1.g](dixon1.g) was a slower exploratory alternative and is omitted from the run.
* [reduced1.g](reduced1.g) exports relators and generator images for the index-19 subgroup. It checks that the largest 11-group quotient of exponent-11 class at most two has order 1331.
* [coef1.py](coef1.py) and [prep1.py](prep1.py) build and verify the forty modules at each of 33 primes. Each non-tensor basis is checked on all 15,120 elements. Every trace is matched to the ordinary character on each conjugacy class.
* [twists1.py](twists1.py) forms Fox blocks for primitive powers of the cyclic characters. [moduli1.py](moduli1.py) evaluates the chosen determinants in enough fields to exceed twice the trace bound. [norms1.py](norms1.py) reconstructs integer traces and evaluates norm determinants. [residual1.py](residual1.py) checks simultaneous full row rank at the remaining primes. [det1.cpp](det1.cpp) uses FLINT's modular and integer matrix operations.

## Separate checks

Set `CROSS=1` to add the independent prime 140449 check using [cross1.py](cross1.py) on all 3,560 pairs of irreducibles. This takes about 155 seconds. Running `python3.12 -B cross1.py` in a retained tree takes about 33 seconds at prime 105337 using 880 pairs after conjugation. These runs by themselves exclude a free abelian part in the kernel.

[getmid1.g](getmid1.g) and [smallab1.py](smallab1.py) independently recheck the earlier order-90,720 kernel input by going first to the quotient by the center of the perfect factor. The first three full minors of the resulting relation matrix have gcd 19. Set `SMALL=0` to omit this last stage. The exploratory [layers1.g](layers1.g) attempts the full index-15,120 step in one pass. It exceeded the chosen memory limit, so the script uses the two-stage computation instead.
