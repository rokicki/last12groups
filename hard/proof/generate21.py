#!/usr/bin/env python3
"""Optional Lean data generator for class 21. Requires NumPy and SciPy.

The output contains only definitions. Lean verifies every required property
of these definitions independently in EdgeCheck, FaceCheck and VertexCheck.
Use --out DIRECTORY to write a comparison copy.
"""
from argparse import ArgumentParser
from pathlib import Path
import numpy as np
import scipy.sparse as sp
import check21 as c


def code(i):
    return i if i >= 0 else 13 + ~i


def decode(i):
    return i if i < 13 else ~(i - 13)


unit, v, f = c.read_table()
assert unit == 8
tags = sorted(c.arc, key=code)
L = {i: sorted(code(l) for l in c.left[t]) for i, t in enumerate(tags)}
R = {i: sorted(code(l) for l in c.right[t]) for i, t in enumerate(tags)}
windows = sorted({tuple(map(code, u[:3])) for u in v})
I = {w: i for i, w in enumerate(windows)}
M = len(windows)
edge = [(I[tuple(map(code, u[:3]))], I[tuple(map(code, u[1:]))], c.turn[u[2]], b)
        for u, b in v.items()]


def distances(use, targets):
    """Capped distance from every (window,residue) to each target at 0."""
    arcs = np.asarray([(4*i+r, 4*j+(r+h) % 4, b)
                       for i, j, h, b in edge if use[i] and use[j]
                       for r in range(4)]).reshape(-1, 3)
    graph = sp.coo_matrix((arcs[:, 2], (arcs[:, 0], arcs[:, 1])),
                          shape=(4*M, 4*M)).tocsr()
    d = sp.csgraph.dijkstra(graph.T.tocsr(), directed=True, indices=4*targets, limit=16.)
    return np.minimum(16, d).astype('int8')


def divide():
    use = np.ones(M, bool)
    current = np.arange(M)
    d = distances(use, current)
    # Requiring an initial step detects four short returns. These states
    # receive the exceptional rank and are handled by alternation in Lean.
    first = np.full((M, M), 16, dtype='int8')
    for i, j, h, b in edge:
        first[:, i] = np.minimum(first[:, i], b + d[:, 4*j+h])
    bad = np.flatnonzero(np.diag(first) < 16)
    assert len(bad) == 4
    todo = use.copy()
    todo[bad] = False
    ranks = np.zeros(M, int)
    rows = []
    while any(todo):
        # Select a maximal set of targets pairwise at distance >=16
        # in both directions. Each set needs just one potential vector.
        clash = (first < 16) | (first.T < 16)
        np.fill_diagonal(clash, False)
        order = np.where(todo[current])[0]
        packet = []
        while len(order):
            conflicts = clash[order][:, order].sum(1)
            selected = order[np.argmin(conflicts)]
            packet.append(selected)
            order = order[(~clash[selected, order]) & (order != selected)]
        roots = current[packet]
        ranks[roots] = len(rows)
        row = np.minimum.reduce(d[packet]).astype('int8')
        row[np.repeat(~use, 4)] = 0
        rows.append(row)
        use[roots] = False
        todo[roots] = False
        if not any(todo):
            break
        # A path on which k is the least rank can never use a state
        # of lower rank. Recomputing periodically shrinks the table.
        if len(rows) % 15 == 0 or len(roots) < 3 or 4*len(roots) >= len(current):
            current = np.where(todo)[0]
            d = distances(use, current)
            first = d[:, 4*current]
    assert len(rows) == 127
    ranks[bad] = len(rows)
    labels = np.array(rows)
    for i, j, h, b in edge:
        for a in range(4):
            k = min(ranks[i], ranks[j]) + 1
            assert np.all(labels[:k, i*4+a] <= labels[:k, 4*j+(a+h) % 4] + b)
        if ranks[i] < len(rows) and ranks[i] <= ranks[j]:
            assert labels[ranks[i], i*4] == 0
            assert labels[ranks[i], j*4+h] + b >= 16
    return labels, ranks


def hexint(a):
    return '0x%x'%int.from_bytes(bytes(a),'little') if any(a) else '0'
def gen(dir,dist,rank):
    with (dir/'Table.lean').open('w',encoding='utf-8') as out:
        def wr(x=''):print(x,file=out)
        wr("""import Class21.Pay
/-!
Generated from weights21.txt. The byte for outer arguments a,b is at
offset 26*a+b of the entry selected by the central arguments l,i.
The low nibble stores V and the high nibble stores F+3.
-/
namespace Class21
namespace Cert

def tags : List Tag := """+str(list(range(26))))
        for nm,A in [('left',L),('right',R)]:
            wr('\ndef '+nm+'Rows : List (List Tag) := [')
            wr(',\n'.join('  '+str(sorted(A[i])) for i in range(26)))
            wr(']')
            wr('def '+nm+' (i : Tag) := ('+nm+'Rows[i.val]?).getD []')
        for l in range(26):
            entries=[]
            for i in range(26):
                g=bytearray(26*26)
                for a in range(26):
                    for b in range(26):
                        key=tuple(map(decode,(a,l,i,b)))
                        z=v.get(key,0)
                        t=f.get(key,-3)+3
                        assert 0<=z<16 and 0<=t<16
                        g[26*a+b]=z+16*t
                entries.append(hexint(g))
            wr('\ndef row'+str(l)+' : List Nat := [\n  '+',\n  '.join(entries)+'\n]')
        wr('\ndef table : List (List Nat) := ['+', '.join('row'+str(i)for i in range(26))+']')
        wr("""
def wordAt (l i : Tag) := (((table[l.val]?).getD [])[i.val]?).getD 0
def byteAt (a l i b : Tag) := wordAt l i >>> (8*(26*a.val+b.val))
def weights : Prices where
  V := fun a l i b => byteAt a l i b % 16
  A := fun a l i b => (byteAt a l i b >>> 4) % 16

theorem mem_tags : \u2200 i, i \u2208 tags := by decide +kernel
theorem mem_left : \u2200 l i, linked l i \u2192 l \u2208 left i := by decide +kernel
theorem mem_right : \u2200 l i, linked l i \u2192 i \u2208 right l := by decide +kernel

end Cert
end Class21""")
    with (dir/'Distances.lean').open('w',encoding='utf-8') as out:
        def wr(x=''):print(x,file=out)
        wr("""import Class21.Vertex
/-!
Generated potential vectors. The table is indexed in the order l,i,a.
For each start residue 0 to 3, byte k of the corresponding numeral
gives a potential for a walk whose least rank is k.
-/
namespace Class21.Cert

def datum (k d0 d1 d2 d3 : Nat) : RowData :=
  \u27e8k,fun s => [d0,d1,d2,d3][s.val]?.getD 0\u27e9
def blank := datum 0 0 0 0 0""")
        for l in range(26):
            sub=[]
            for i in range(26):
                S=[]
                for a in range(26):
                    j=I.get((a,l,i))
                    if j is None:S.append("blank");continue
                    S.append('datum %d '%rank[j]+' '.join(hexint(dist[:,4*j+r]) for r in range(4)))
                if all(e=='blank' for e in S):sub.append('[]')
                else:sub.append('[\n    '+',\n    '.join(S)+'\n  ]')
            wr('\ndef level'+str(l)+' : List (List RowData) := [\n  '+',\n  '.join(sub)+'\n]')
        wr('\ndef vectors : List (List (List RowData)) := ['+', '.join('level'+str(i)for i in range(26))+']')
        wr("""
def data (a l i : Tag) : RowData :=
  (((((vectors[l.val]?).getD [])[i.val]?).getD [])[a.val]?).getD blank

end Class21.Cert""")

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[2] / "lean" / "Class21")
    dest = parser.parse_args().out
    dest.mkdir(parents=True, exist_ok=True)
    gen(dest, *divide())
    print(f"Wrote Table.lean and Distances.lean under {dest}")
