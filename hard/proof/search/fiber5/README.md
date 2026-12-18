# Checking the deeper abelianization for class 5

The derivation is in [fiber5.md](../../fiber5.md). This calculation uses GAP 4.13.0, Python 3.12 with NumPy, and a C++17 compiler with FLINT and GMP. Run in this directory. The include and library options below are for the local Homebrew installation.

~~~sh
gap -q -T -r -b -A exp5.g
cmp k5new.py k5data.py
c++ -O3 -std=c++17 -shared -fPIC -I/opt/homebrew/include -L/opt/homebrew/lib minor.cpp -lflint -lgmp -o minor.so
python3.12 -B testminor.py
~~~

GAP verifies the two free group substitutions are inverse, builds the index-12 presentation, passes to its derived subgroup $K$, and checks both the 3-part calculation and the coordinates in the class-two quotient. The output includes a presentation of $K$ and a table of commutators. The Python check imports the saved copy. GAP simplification choices can depend on the version. If the generated data differ, compare them before using the two computations together.

The test with NumPy assertions enabled verifies that each form is the sum of the stated alternating forms, checks the complementary basis, evaluates all relators and obtains exact integer determinants from FLINT. The matrices use the six generators and thirty relations of the saved GAP presentation. The compiled helper takes integer arrays of those exact dimensions. On the local machine the determinant sweep took about 29 seconds. The output ended with 2080 successes, requiring between one and eight minors per case.

The following exploratory scripts are separate.

* [fib5.py](fib5.py) studies lengths of the relators at different shifts. [white5.py](white5.py) minimizes those lengths under Whitehead moves. [eliminate5.py](eliminate5.py) tries generator elimination, multiplication of relators, and further changes of basis.
* [fib5.g](fib5.g) prints the 3-quotient orders, generating coordinates and commutators. [series5.g](series5.g) prints the abelianizations of the successive terms in the finite maximal 3-quotient.
