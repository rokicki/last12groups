# Class 2 coset enumeration and completion experiments

These are resource-intensive exploratory computations. The [group theory](../../class2.md) and the [closing word checker](../../check2closing.py) can be read and verified without running them.

| Trial | Controls | Outcome for the target |
|---|---|---|
| [First ACE batch](first.log) | Killing $w$ gave the expected indices 76 in $F$ and 228 in $G$ | 35 table overflows, 5 timeouts |
| [Larger ACE batch](large2.log) | Killing $(pq)^3$ in the index-four subgroup gave order 57 | 32 table overflows, 8 timeouts |
| Knuth-Bendix on the index-$k$ presentation | Confluent with orders 168 and 3528 for $k=2,3$ | See the [experiment log](../../WORKLOG.md) |

[cosets2.py](cosets2.py) generates the shift-kernel and whole-group tests. [acebig2.py](acebig2.py) adds the two order-three generators $p,q$, their products and some redundant short consequences. The 7,500 million integer slots used with four columns in the larger batch hold 1,874,999,998 cosets. The time allowance for these tests was 3,900 seconds each. Overflow means that the allocated coset table filled before the enumeration closed. Neither outcome establishes an infinite index.

[triangle_kb.py](triangle_kb.py) writes relators and candidate goals for the completion run. The commands `python3 -B triangle_kb.py 2 pq`, `python3 -B triangle_kb.py 3 pq` and `python3 -B triangle_kb.py 4 pq` only print input words. The batch scripts are examples for a large Linux machine with systemd memory limits. They assume local executable locations and allocate substantial resources. Adapt paths, process counts and limits to the host before use. [The separate target tests](../maps2/README.md) use C++ searches for maps of the perfect kernel.
