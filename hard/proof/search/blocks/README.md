# Searching for short free generators in class 12

[The final argument](../../short12.md) uses the integer table [turnweights12.txt](../../turnweights12.txt). Verify it independently from this directory with `python3 -B ../../check12short.py`. There is no numerical dependency in that verification.

For the numerical search, [qcolor12.py](qcolor12.py) uses the initial index modulo three together with a second coloring of the edges of the cover. [rq12.py](rq12.py) rounds the resulting solution to integers by SAT, testing new inequalities at each stage. The following needs Python 3.12 with NumPy, SciPy and python-sat, and a C++17 compiler.

~~~sh
export PYTHONPATH="../..:.."
c++ -std=c++17 -O3 -fPIC -shared ../cyc.cpp -o cyc.so
python3.12 -B -u qcolor12.py 2
python3.12 -B -u rq12.py 30
~~~

The first run can take several minutes. The second reads a local solver snapshot and writes `qcweights30.txt`. A new run may give a different table because an optimum need not be unique. Run the exact checker on any replacement before using it. Only read pickle files produced by your own runs.

The earlier experiments in this directory study turns at junctions between blocks, single-corner weights and larger alphabets. [turns12.md](../../turns12.md) describes one intermediate result.
