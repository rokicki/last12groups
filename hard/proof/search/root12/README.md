# Trying to use the class 5 root

These exploratory scripts use $t,x,g$ as in [class5.md](../../class5.md) and $s=g^{-1}$. They test whether a simpler relative presentation over the larger cyclic subgroup could replace the original one.

The index-12 subgroup $D$ has abelianization of order 13. Its derived subgroup $N$ has abelianization $C_3^6$. The first program below computes the orders of the candidate identities in all the 3-quotients of $N$ through class seven. The second finds an index-three subgroup of $N$ whose action on 468 cosets realizes the quotient $G/N'$ of order 113724. It exports two permutations in Python format.

```sh
gap -q -T -r -b -A g5test.g
gap -q -T -r -b -A rep5.g
python3.12 -B rel5.py
python3.12 -B qual.py
gap -q -T -r -b -A qual.g > qres
gap -q -T -r -b -A checkAlt.g
```

Use a generator $y$ in $D$ and put $y_i=s^iys^{-i}$. For the natural choice $y=xs^{-3}$ the first quotient test gives four possible length-five relators of exponent sum one up to rotation and index shift. None gives the required order of the abelianization of $D$ by itself.

The wider test considers all $y$ in the image of $D$ generating the quotient together with $s$, up to the shift. The shift acts by multiplication by 3 modulo 13. The exponent sum condition leaves sign patterns +++-- and ++-+- after rotation and inversion. The script qual.py uses NumPy to test whether the product of the values of the signed relator polynomial at the twelve roots of unity has absolute value 13. This is the determinant of the circulant relation matrix. It gives 48 candidates after the congruence modulo 13 and the determinant test. The calculation is a numerical screening test.

qual.g found 728 candidate generator orbits generating the quotient and 40 hits on 20 distinct relators. The file pass5.g is the list of those 20 patterns, with a negative integer $-1-i$ encoding $y_i^{-1}$. In **every one of the 20 cases** the corresponding subgroup of index 156 of the new group has abelianization $C_3^{12}$, whereas $N$ has $C_3^6$. The check in checkAlt.g uses the homomorphism mapping $y$ to a 13-cycle and $s$ to an element of order 12 conjugating the cycle to its cube. Thus these short alternatives fail to capture all the original relations.

## The subgroup of index two

After running rep5.g, these scripts reproduce the tests in the order-six splitting.

~~~sh
python3.12 -B hn.py
gap -q -T -r -b -A hn0.g
gap -q -T -r -b -A hn1.g
python3.12 -B hnhits.py
gap -q -T -r -b -A hn2.g
gap -q -T -r -b -A omit.g
~~~

For this experiment put $D=G'$ and $K=D'$. In $D\rtimes C_6$ write $y_i=t^iyt^{-i}$, with $y$ any candidate generator in $D$. Conjugation by $t$ acts on $D_{\mathrm{ab}}$ by the ninth power. A possible single cyclic relator has coefficient polynomial $f$ whose value at 9 vanishes modulo 13, and the product of its values on the sixth roots of unity must be $\pm13$. Thus the squared magnitudes at $1,-1$ and a primitive sixth root are all 1, and the squared magnitude at a primitive third root is 13. Parseval gives $\sum_i f_i^2=5$. A coefficient of magnitude 2 is impossible because 2 is not a power of 9 modulo 13. Up to inverting and shifting the relator the remaining coefficient vector is $(0,1,-1,1,1,-1)$. One can check it by placing the zero at index 0 and choosing the two negative positions among the five remaining positions.

The test enumerates cyclically reduced words with those signed counts. At lengths five and seven there are 24 and 1200 candidates respectively up to cyclic permutation. None matches the abelianization of $K$ and the first four orders in its lower exponent-3 tower simultaneously. At length nine I restricted the test to the specific $y=xs^{-3}$. Of 78000 candidates, 121 worked in the quotient of order 113724. None of these gave the correct abelianization of $K$.

The final script tries deleting one relation in the 11-generator presentation for $D$ in [class5.md](../../class5.md). The abelianizations agree, but the class-two quotient exponent changes from 12 to 15. The [deficiency computation](../../deficiency5.g) now rules out balanced presentations of $D$ in general, so there is no need to extend these particular searches.
