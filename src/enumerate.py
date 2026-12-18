#!/usr/bin/env python3
"""Enumerate group presentations of total relator length n, up to the obvious
equivalences, and apply the cheap reductions.

A presentation is a set of relators over generators a,b,c,... (capital = inverse).
Two presentations are "obviously equal" if one is obtained from the other by
  * reordering relators,
  * rotating a relator or replacing it by its inverse,
  * renaming generators (any permutation, any generator swapped with its inverse).
Each class is represented by its least member (see canon()).

Dropped as not interesting (the group is infinite, or already has a presentation
of smaller total length):
  D1  a relator that is not cyclically reduced            (shorter presentation)
  D2  a repeated relator (up to rotation/inversion)       (shorter presentation)
  D3  a relator of length 1                               (shorter presentation)
  D4  a relator of length 2 in two different generators   (eliminate one: shorter)
  D5  a generator occurring exactly once in the whole
      presentation                                        (eliminate it: shorter)
  D6  fewer relators than generators                      (infinite)
  D7  the generators fall into two sets with no relator
      involving both (free product)                       (infinite, or a factor is
                                                           trivial: shorter)
D1-D4 are applied while generating; D5-D7 are applied afterwards and counted.

Usage: enumerate.py N [PROCS [NPARTS]]   (PROCS worker processes; each shape split
into NPARTS slices; progress on stderr; the output does not depend on either).

Output: one line per presentation, relators separated by spaces, e.g. "aaa abAbbbaB".
"""
import time
import sys, itertools
from math import gcd

LET = "abcde"

def inv(w):                      # w is a tuple of nonzero ints, +g / -g
    return tuple(-x for x in reversed(w))

def necklace(w):                 # least rotation of w or its inverse
    best = None
    for v in (w, inv(w)):
        for i in range(len(v)):
            r = v[i:] + v[:i]
            if best is None or key(r) < key(best):
                best = r
    return best

def key(w):                      # order letters a < A < b < B < ...
    return tuple(2 * abs(x) - (x > 0) for x in w)

def cyc_reduced_words(k, n):
    """All cyclically reduced words of length n over k generators, as necklaces."""
    letters = [s * g for g in range(1, k + 1) for s in (1, -1)]
    out = set()
    def rec(w):
        if len(w) == n:
            if w[0] != -w[-1] or n == 1:
                out.add(necklace(tuple(w)))
            return
        for x in letters:
            if w and x == -w[-1]:
                continue
            w.append(x)
            rec(w)
            w.pop()
    # fix nothing: n <= 9 and k <= 5 keep this small enough
    rec([])
    return sorted(out, key=key)

def pkey(p):
    return (tuple(len(w) for w in p), tuple(key(w) for w in p))

_MAPS = {}
def code_maps(k):
    """All signed permutations of k generators as tables on letter codes
    (code of +g is 2g-1, of -g is 2g: exactly the order used by key())."""
    if k not in _MAPS:
        ms = []
        for perm in itertools.permutations(range(1, k + 1)):
            for signs in itertools.product((1, -1), repeat=k):
                t = [0] * (2 * k + 1)
                for g in range(1, k + 1):
                    h = perm[g - 1]
                    pos, neg = (2 * h - 1, 2 * h) if signs[g - 1] > 0 else (2 * h, 2 * h - 1)
                    t[2 * g - 1] = pos
                    t[2 * g] = neg
                ms.append(t)
        _MAPS[k] = ms
    return _MAPS[k]

def canon(p, k):
    """Least image of the presentation p under signed permutations of generators.
    Works on letter codes, where comparing tuples is comparing by key(); gives the
    same answer as the direct definition (canon_slow), several times faster."""
    cw = [tuple(2 * x - 1 if x > 0 else -2 * x for x in w) for w in p]
    ci = [tuple(-2 * x - 1 if x < 0 else 2 * x for x in reversed(w)) for w in p]   # inverses
    best = None
    for t in code_maps(k):
        q = []
        for w, wi in zip(cw, ci):
            v = tuple([t[c] for c in w])
            u = tuple([t[c] for c in wi])
            m = v if v < u else u
            for i in range(1, len(v)):
                r = v[i:] + v[:i]
                if r < m:
                    m = r
                r = u[i:] + u[:i]
                if r < m:
                    m = r
            q.append((len(m), m))
        q.sort()
        if best is None or q < best:
            best = q
    return tuple(tuple((c + 1) // 2 if c & 1 else -(c // 2) for c in m) for _, m in best)

def canon_slow(p, k):
    """Reference implementation of canon(), straight from the definition."""
    best = None
    for perm in itertools.permutations(range(1, k + 1)):
        for signs in itertools.product((1, -1), repeat=k):
            m = {}
            for g in range(1, k + 1):
                m[g] = signs[g - 1] * perm[g - 1]
                m[-g] = -m[g]
            q = sorted((necklace(tuple(m[x] for x in w)) for w in p),
                       key=lambda w: (len(w), key(w)))
            q = tuple(q)
            if best is None or pkey(q) < pkey(best):
                best = q
    return best

def show(p):
    return " ".join("".join(LET[abs(x) - 1] if x > 0 else LET[abs(x) - 1].upper() for x in w) for w in p)

def partitions(n, r, lo=2):
    """Non-decreasing r-tuples of integers >= lo with sum n."""
    if r == 1:
        if n >= lo:
            yield (n,)
        return
    for a in range(lo, n // r + 1):
        for rest in partitions(n - a, r - 1, a):
            yield (a,) + rest

def connected(p, k):
    par = list(range(k + 1))
    def f(x):
        while par[x] != x:
            x = par[x]
        return x
    for w in p:
        gs = sorted(set(abs(x) for x in w))
        for g in gs[1:]:
            par[f(g)] = f(gs[0])
    return len(set(f(g) for g in range(1, k + 1))) == 1

_WORDS = {}
def words_for(k, L):
    """Necklaces of length L over k generators (cached per process); D4 applied."""
    if (k, L) not in _WORDS:
        ws = cyc_reduced_words(k, L)
        if L == 2:                           # D4: only squares
            ws = [w for w in ws if abs(w[0]) == abs(w[1])]
        _WORDS[(k, L)] = ws
    return _WORDS[(k, L)]

def shapes(n):
    """All (number of generators, relator lengths) shapes for total length n."""
    for k in range(1, n // 2 + 1):          # every relator has length >= 2 (D3)
        for r in range(k, n // 2 + 1):       # D6: at least k relators
            for lens in partitions(n, r):
                if max(lens) <= n - 2 * (k - 1):
                    yield k, lens

def do_shape(task):
    """One shape, or the slice `part` of `nparts` of it (split on the first choice)."""
    k, lens, part, nparts = task
    res = set()
    stats = {"raw": 0, "D5": 0, "D7": 0}
    # choose relators length by length, without repetition (D2)
    groups = [(L, len(list(g))) for L, g in itertools.groupby(lens)]
    choices = [itertools.combinations(words_for(k, L), m) for L, m in groups]
    # slice the group with the most candidate words, so the slices are even
    big = max(range(len(groups)), key=lambda i: len(words_for(k, groups[i][0])))
    choices[big] = itertools.islice(choices[big], part, None, nparts)
    for combo in itertools.product(*choices):
        p = tuple(w for part_ in combo for w in part_)
        cnt = {}
        for w in p:
            for x in w:
                cnt[abs(x)] = cnt.get(abs(x), 0) + 1
        if len(cnt) != k:        # must use all k generators
            continue
        stats["raw"] += 1
        if min(cnt.values()) == 1:
            stats["D5"] += 1
            continue
        if not connected(p, k):
            stats["D7"] += 1
            continue
        res.add((k, canon(p, k)))
    return task, res, stats

def enumerate_n(n, stats, procs=1, nparts=1):
    """Shapes are independent (k and the relator lengths are invariants of the
    canonical form), so they can be done in any order or in parallel; the result is
    sorted at the end, so the output does not depend on procs or nparts.
    Progress goes to stderr, one line per finished task."""
    res = set()
    T0 = time.time()
    tasks = [(k, lens, part, nparts) for k, lens in shapes(n) for part in range(nparts)]
    if procs > 1:
        import multiprocessing
        pool = multiprocessing.Pool(procs)
        results = pool.imap_unordered(do_shape, tasks)
    else:
        results = map(do_shape, tasks)
    done = 0
    for (k, lens, part, _), r, st in results:
        res |= r
        for key_ in st:
            stats[key_] += st[key_]
        done += 1
        print(f"n={n} [{done}/{len(tasks)}] gens={k} relator lengths={list(lens)}"
              + (f" part {part + 1}/{nparts}" if nparts > 1 else "")
              + f": {len(r)} found; total raw {stats['raw']}, distinct {len(res)}, "
              f"{time.time() - T0:.0f} s", file=sys.stderr, flush=True)
    return sorted(res, key=lambda t: (t[0], pkey(t[1])))

if __name__ == "__main__":
    n = int(sys.argv[1])
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    nparts = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    stats = {"raw": 0, "D5": 0, "D7": 0}
    ps = enumerate_n(n, stats, procs, nparts)
    for k, p in ps:
        print(show(p))
    print(f"n={n}: {len(ps)} presentations (raw {stats['raw']}, dropped D5 {stats['D5']}, D7 {stats['D7']})", file=sys.stderr)
