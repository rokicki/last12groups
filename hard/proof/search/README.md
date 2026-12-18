# Discovery code for the weight searches

These are working scripts preserved to reproduce the experiments. The Python checkers in the parent directory and the Lean development are independent of the search programs. The boundary checkers read the integer data in nonnegative21.txt. Only the final, exact inequalities constitute the certificate.

I used Python 3.12 with NumPy and SciPy. Some of the experimental scripts use SciPy's private HiGHS interface. Run from this directory. The executable commands below do not require access to the internet. The longer programs generate local files matching the patterns in .gitignore.

```sh
python3.12 -B refwt.py 12
python3.12 -B arc.py 12 51 21
python3.12 -B opt12.py
python3.12 -B try2.py
python3.12 -B extcheck.py
```

* **refwt.py** stores the presentations in Cs. Its first number is the order of the torsion letter $a$. Uppercase denotes inverse. In entry 12 the free letter $b$ denotes the census $c$ and the torsion letter $a$ denotes the census $b$. Entry 51 means the order-six form of class 5, obtained using the census entry `aaa abb acBCCC`. An initial approach keeps the original face boundaries.
* **arc.py** enumerates ways to partition the relator into shared runs. A corner variable knows the neighboring face corners across its two adjacent arcs. For a face the program checks the upper bound $k-2$ with all combinations of adjacent faces. At a vertex it separates closed walks of total turn zero modulo the torsion order and cost below the current target. A target of 2 would suffice for a closed-map proof. The complement operator on an index represents the reversed orientation.
* **exact12.py** and **simple.py** test and simplify the larger corner-weight solutions for class 12. **small12.py** and **opt12.py** look for the smaller symmetric endpoint table by integer programming, testing uniform budgets and equal endpoint weights before the flexible version. **checker.py** stores the small interior table. **try2.py** fits the exterior rows for the two successful exponents. The attempted exponent 5 failed with this interior table. **extcheck.py** checks the resulting walks.
* **merge.py** is an experiment with gluing pairs of triangular faces into larger faces. This did not close the gap for class 5.

## Faster separation and four-corner weights

```sh
c++ -std=c++17 -O3 -fPIC -shared cyc.cpp -o cyc.so
python3.12 -B -u high.py B12 B51 B21 Q51
python3.12 -B -u high.py q21
```

The C++ code searches for cheap walks in a graph enlarged by a residue coordinate. In high.py the B version uses the basic corner variables above. The Q version uses weights at a vertex indexed by four successive corners and a face allocation depending on nearby faces. Across each edge the two endpoint charges together must fit into the two allocations. Only violated inequalities are added after each simplex run. A lower-case mode can stop on the first demonstrated upper bound strictly below 2. Upper-case continues to numerical optimality if possible. The limit of 200 iterations may leave the search incomplete.

| Run | Observed target | Conclusion so far |
|---|---|---|
| B12 | 2 | led to the simpler integer table |
| B51 | 1.8947368421 | consistent with $36/19$ |
| Q51 | 1.8947368421 | four-corner refinement gave the same obstruction |
| B21 | 1.9692307692 | consistent with $128/65$ |

A target below 2 diagnoses a limitation of the tested inequalities. It does not decide finiteness or show the existence of a sphere. See [the work log](../WORKLOG.md) for further runs.

## Local adjustments chosen by column generation

The experimental [columns.py](columns.py) reuses high.py and the output of its B runs. It starts with half the sum of the two adjacent triple weights as the cost at an edge endpoint. On the face side, use half the two endpoint-corner weights belonging to that face. The two totals agree across each edge.

The program optimizes coefficients of additional local adjustments. Each adjustment lives on one orbit of edges and satisfies the entire set of four-corner inequalities on those edges. Given the current optimum, it reads the marginal frequencies of face and vertex patterns from the dual solution. A small LP per edge orbit finds an adjustment with positive gain against those frequencies, when one exists. This adds columns only to the master problem. The program also separates new rows for face, vertex and nonnegativity violations.

From this directory, after building cyc.so and running B51 and B21, use

```sh
python3.12 -B -u columns.py 51
python3.12 -B -u columns.py 21
```

The class 5 control reproduced $36/19$. The class 21 run improved an upper bound within the restricted family from about 1.96923 to above 1.9979 in the first minute. Finite numerical solutions are candidates for an integer certificate. The objective alone does not certify any conclusion about the group. Saved pickle files are disposable scratch output for these particular runs.

### Reaching the bound for class 21

The [warm.py](warm.py) variant reuses the simplex basis while adding columns and rows. The [mix.py](mix.py) variant uses all four-corner variables on the orbit of the double arc $(-12,8)$. For fixed $a,c$ in the convention of [the proof](../class21.md) it introduces an auxiliary number $Z$ bounding $V(a,l,i,b)-F(c,l,i,b)$ from above for every $b$. It bounds $V(c,j,r,d)-F(a,j,r,d)$ by $-Z$ for every $d$. This is equivalent to the arc inequality and replaces the Cartesian product over $b,d$ by two lists. The other orbits use triple weights with selected extra columns.

The commands below describe the discovery path. These are exploratory LP runs. I used intermediate files written by the first two processes after roughly 91 and 179 columns respectively. The numerical path and the final denominators can depend on those snapshots, the solver version and tie breaking. Load pickle files only from your own searches.

~~~sh
python3.12 -B -u warm.py col21 3
python3.12 -B -u mix.py warm21 1
cp mix1.pkl success21.pkl
python3.12 -B exactmix.py
python3.12 -B checkexact.py
~~~

The mixed model reached 2 after 13 refinements. [exactmix.py](exactmix.py) takes the tight equations, clears the initial denominators by multiplying by six, and uses sparse integer elimination followed by rational back substitution. The system had rank 1215 in 1215 variables. The first line of cost21.txt followed by table21.txt produced [the original exact certificate](original21.txt). The [slack.py](slack.py) experiment with a higher target produced no strict bound above 2.

### Small weights

[round21.py](round21.py) reproduces the scale reduction from the saved exact certificate without repeating the numerical search. It uses python-sat as well as the packages above. Each value at scale 8 may round up or down. For each inequality, add clauses forbidding more than the allowed number of unit increases from its minimum possible left hand side. Start with all arc and face inequalities and add a new batch of vertex inequalities at each step. Repeated variables in an inequality keep their multiplicities. The resulting table still needs exact verification.

~~~sh
c++ -std=c++17 -O3 -fPIC -shared cyc.cpp -o cyc.so
python3.12 -B round21.py 8
~~~

The checked-in [small certificate](../weights21.txt) is the resulting rounded21.txt. Equally valid tables may differ. Only the Python standard library is needed for the independent check in the parent directory.

### Second numerical source for class 21

The direct high.py q21 run also reached 2. Run qround.py on the resulting local q21.pkl to try small integer scales. The [second checked table](nonnegative21.txt) came from scale 60 on this path. Every allocation is nonnegative. For a separate verification, copy check21.py to an empty temporary directory and copy nonnegative21.txt to weights21.txt there, then run the copied checker. Neither the discovery scripts nor any pickle data are needed for verification.

### Class 21 boundary tables

From here, with cyc.so compiled as above, the following programs search for extensions of nonnegative21.txt and export the resulting numerical solutions.

~~~sh
python3.12 -B -u ex21.py 0 3
python3.12 -B vr.py out0 out3
python3.12 -B -u fitlocal.py
python3.12 -B exportfree.py free21local
~~~

The first two produce extra0.txt and extra3.txt corresponding to [edge21_0.txt](../edge21_0.txt) and [edge21_3.txt](../edge21_3.txt). The last two produce free21.txt from out0.pkl. [mixrim.py](mixrim.py) sets up the two exterior signs. [fitrim.py](fitrim.py) allows all boundary variables to move. [fitlocal.py](fitlocal.py) starts with the variables containing both signs, then frees more variables using the dual of an auxiliary infeasibility problem. Run the independent integer checkers on any new data before relying on it. The LP is numerical and the rounded results need not be identical on other machines.
