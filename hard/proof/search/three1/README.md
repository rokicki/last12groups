# Cyclic relations in three generators for class 1

The [three-generator presentation](../../class1.md) uses the three shifts of `aaaBCbC`. [tri1cyc.py](tri1cyc.py) tests alternatives with the same exponent pattern against the two factors of the known quotient and two possible shift actions. The [run log](logtricyc) records the surviving words.

| Length | Words tested | Passing both factors |
|---|---:|---:|
| 5 | 2 | 0 |
| 7 | 45 | 2 |
| 9 | 729 | 4 |
| 11 | 13,860 | 23 |
| 13 | 265,670 | 421 |

The [subgroup screen](tri1sub.py) compares further abelian invariants. [tripaths.py](tripaths.py) searches for shorter consequences in the putative presentations. Matching a quotient or matching abelian invariants is only a necessary condition for proving equivalence.

Use a disposable working directory with copies of these sources and the [cyclic1](../cyclic1/README.md) sources. First follow the instructions there through `group1.py`, including the shared `generate1.so` library and factor tables. The commands below use a compiler which can find FLINT and GMP. The local test used 12 workers in the two threaded programs.

~~~sh
python3.12 -B tri1cyc.py 5 7 9 11 13
c++ -O3 -std=c++17 -pthread t3ab1.cpp -lflint -lgmp -o t3ab1
for n in 7 9 11 13
do
  ./t3ab1 "$n" 12 < "three$n.txt" > "t3ab$n"
done
c++ -O3 -std=c++17 -shared -fPIC tri1sub.cpp -lflint -lgmp -o tritest.so
python3.12 -B tri1sub.py 7 9 11 13
c++ -O3 -std=c++17 -pthread t3sl.cpp -o t3sl
./t3sl 319 12 < t3sl.in > t3sl.out
c++ -O3 -std=c++17 -shared -fPIC triword.cpp -o triword.so
python3.12 -B tripaths.py 8
~~~

A particular survivor, `CABaCaaba`, supports a partial substitution proved in the [minimal diagram experiments](../minimal/README.md).
