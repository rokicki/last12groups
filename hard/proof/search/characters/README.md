# Trace calculations for small normal subgroups

The definitive proofs and the standalone checks are [projective1.md](../../projective1.md), [projective2.md](../../projective2.md) and [projective5.md](../../projective5.md). The scripts here document how the identities were found. Work in a copy of this directory. GAP and the search scripts write their outputs to the current directory.

## Presentations

~~~sh
gap -q -T -r -b -A genchars.g
gap -q -T -r -b -A pairj1.g
python3 -B provepair1.py
python3 -B trip5.py
PYTHONPATH=../fiber5 python3 -B dcompact5.py
~~~

The files charM_N.txt have the class number M and usually the subgroup index N. For noncyclic abelianizations the index need not distinguish subgroups. The first line is the number of generators, the others are words with signed one-based letters. GAP simplification can give different bases between versions. Use the supplied files for the exact reported experiments. The export char1_j.txt uses the inverse of the shift in class1.md. The file char1_eg.txt is the cyclic presentation. The substitutions found by provepair1.py are in [logproofj1](logproofj1) and verified separately in the class 1 checker.

The output char5_d.txt of trip5.py uses precisely the eight eliminations in the [cover proof](../../projective5.md). The shorter char5_c.txt follows by two changes of basis interleaved with relator multiplication. The substitutions for the old generators in terms of the new ones are first Cac, Cb, c, then a, Ab, c. The definitive proof uses the direct version so no simplification path has to be trusted.

## Pairs

~~~sh
python3 -B unitcert.py 1_j
cmp unit1_j.txt ../../unit1.txt
python3.12 -B char2var.py 1_j 1_3 5_3 5_2 1_2 2_3 2_12
python3.12 -B intchars.py 1_2 5_3 1_3 1_j 5_2 2_12 2_3
~~~

The first two commands require only Python. The remaining commands use SymPy and Singular. [tr2.py](tr2.py) also evaluates words modulo the order-two commutator trace equation for class 2. [lgchar2](lgchar2) and [lgint](lgint) record the exploratory ideal tests. The display of vector space dimension for an integer ring uses the image over the rationals. For a unit ideal the relevant output is the basis element 1. The trial [lift1_j.sing](lift1_j.sing) ran past 150 seconds of CPU time. [polyunit.py](polyunit.py) and [unitcert.py](unitcert.py) use exact integral elimination instead. The second tracks an explicit decomposition of 1.

## Triples

~~~sh
python3 -B trace3.py 5_c 5_d 5_12 1_eg
python3 -B trcol.py 5_c 5_d 5_12 1_eg
python3 -B ../../check5projective.py
~~~

The first command uses Singular. The other two require only Python. [lgtr3](lgtr3) includes preliminary calculations on other subgroups. In [trace3.py](trace3.py) the trace recursion includes a separate Fricke equation for the exploratory ideal test. The independent checker omits that equation and uses sorted tuples for monomials. The compact encoding in the exploratory program assumes exponents below 32.

[trelim.py](trelim.py) stalled at degree three. The degree-four variant t2.py hit a large-coefficient guard. Dropping rows with large coefficients in t3.py or t4.py and retaining only monic pivots in trelim4.py did not consistently recover the needed identities. [trcol.py](trcol.py) processes the leading column as a whole before proceeding. It certifies the same four identities for all three bases of the class 5 subgroup and for the cyclic class 1 subgroup. In its diagnostic output the first defect tests whether the constant 1 lies in the row span. Only the four remaining defects are needed for triangularity. The production verifier regenerates its own inputs and computes these four remainders directly.
