# Minimal diagram experiments in class 1

[The class 1 argument](../../class1.md) gives several sets of relators for the derived group $J$. Try to exclude an arc in a diagram of minimal total cost when the two incident faces can be replaced by a strictly cheaper filling. [minrel.py](minrel.py) lists the relators and local tests. [minstar.py](minstar.py) generates vertex patterns. [mincore.py](mincore.py) builds numerical weight problems. An objective below 2 only shows that the tested family of weights has stalled.

For the three-generator presentation write $R_a=$ `aaaBCbC` and let $R_b,R_c$ be its cyclic shifts in the alphabet. Let $R_a^*=$ `CbCaaaB`, a cyclic permutation of $R_a$. In the free group,
$$S_a=c^{-3}(c^{-1}R_c c)R_a^*R_c^{-1}c^3={\mathtt{CABaCaaba}}.$$
This is the relation tested by the [three-generator screen](../three1/README.md). When $R_c$ is retained, replacing $R_a$ by $S_a$ preserves the normal closure. By rotation and successive replacement, any two of the three can be changed. This argument does not justify replacing all three together.

From this directory, with NumPy and SciPy installed, use

~~~sh
export PYTHONPATH="../..:.."
c++ -std=c++17 -O3 -fPIC -shared ../cyc.cpp -o cyc.so
python3.12 -B -u testmin.py Wrrs Wrss
~~~

[The mixed run](logmixed) gave 1.9918116684 with one replacement and 1.9551914603 with two. The all-$S$ candidate reached 2 numerically. Its equivalence to the original group remains unproved. Other experiments appear in [logmin](logmin), [logmin2](logmin2) and [logscan](logscan).
