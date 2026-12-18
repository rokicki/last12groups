"""Reduce a class 21 certificate to small integers using an incremental SAT solver.

Requires the same dependencies as high.py, plus python-sat. The output still
has to pass ../check21.py. Run from the directory containing cyc.so.
"""
from itertools import combinations
from pathlib import Path
from sys import argv

import numpy as np
from pysat.solvers import Solver

from high import Arc, Cs, LP, violations


def read_weights(graph, path):
    values = [None] * graph.n
    with open(path) as source:
        unit = int(next(source))
        for line in source:
            kind, *data = line.split()
            a, b, c, d, v = map(int, data)
            values[graph.tab[kind, (a, b, c, d)]] = v
    values[0] = 2 * unit
    assert None not in values
    return unit, values


def solve(graph, scale, old_unit, old):
    # Each variable can take the floor or ceiling of the rescaled weight.
    low = [scale * v // old_unit for v in old]
    high = [-(-scale * v // old_unit) for v in old]
    sat = Solver(name="cd195")

    def leq(indices, rhs):
        # The minimum contribution is low[i] or -high[i] according to sign.
        # A literal is true if the corresponding contribution is the smaller
        # one. Forbid every choice of rhs+1 increases above the minimum.
        literals = []
        for i in indices:
            rhs -= low[i] if i > 0 else -high[-i]
            if high[abs(i)] != low[abs(i)]:
                literals.append(-i)
        assert rhs >= 0
        for sub in combinations(literals, rhs + 1):
            sat.add_clause(sub)

    for a, b, c, d in graph.pairs.tolist():
        leq((a, b, -c, -d), 0)
    for matrix in graph.F:
        for face in matrix.tolist():
            leq(face, scale * (len(face) - 2))
    while sat.solve():
        values = low[:]
        for i in sat.get_model():
            if i > 0:
                values[i] = high[i]
        weights = np.array(values, dtype=float)
        missing = list(violations(graph.N, graph.b.p, graph.b.minlen,
                                  graph.verts, weights, 2*scale, 5))
        print("Vertex violations returned", len(missing), flush=True)
        if not missing:
            sat.delete()
            return values
        for row in missing:
            leq([-i for i in row], -2*scale)
    sat.delete()
    raise ValueError("No solution within these rounding intervals")


if __name__ == "__main__":
    graph = LP(Arc(*Cs[21]), True)
    scale = int(argv[1]) if len(argv) > 1 else 8
    source = Path(argv[2]) if len(argv) > 2 else Path("original21.txt")
    result = solve(graph, scale, *read_weights(graph, source))
    with open("rounded21.txt", "w") as dest:
        print(scale, file=dest)
        for (kind, indices), i in sorted(graph.tab.items()):
            print(kind, *indices, result[i], file=dest)
