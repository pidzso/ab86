"""Census of triangulations without a drawing on the n x (n+1) grid, read from the result files.

Usage: python census.py            (run from this folder; needs networkx)

Reads data/search1_results.zip (search1/gridsearch.py: all triangulations with 7 to 12
vertices, stacked triangulations with 13 vertices) and data/search2_results.zip,
data/search2_stacked14.zip (search2/gosearch: stacked triangulations with 4 to 14 vertices).
Prints per program and n: the number of graphs, the number of stacked ones, the number without a
drawing on n x (n+1) (all and stacked), and the number without a drawing on n x (n+2) and on
(n+1) x (n+1) (a grid a file does not cover for a graph counts as "without"). Then matches the
stacked failures of the two programs for n = 7, ..., 13 up to isomorphism, counts the failures
that do not contain B7 as a subgraph, and prints the edge lists of the failures that are not
stacked. Exit status 0 iff the matching is complete.
"""
import collections
import csv
import io
import os
import sys
import zipfile

import networkx as nx
from networkx.algorithms import isomorphism

HERE = os.path.dirname(os.path.abspath(__file__))
csv.field_size_limit(10 ** 8)


def rows(zname):
    with zipfile.ZipFile(os.path.join(HERE, "data", zname)) as z:
        for name in z.namelist():
            with z.open(name) as fh:
                yield from csv.DictReader(io.TextIOWrapper(fh, newline=""))


def load(znames, prog):
    verdicts = collections.defaultdict(dict)   # (n, edges) -> grid -> True/False
    stacked = {}
    for zn in znames:
        for r in rows(zn):
            key = (int(r["n"]), r["edges"])
            if prog == 1:
                v = r["verdict"] == "drawing"
                stacked[key] = r["stacked"] == "1"
            else:
                v = {"yes": True, "no": False}[r["verdict"]]
                stacked[key] = True
            verdicts[key][r["grid"]] = v
    return verdicts, stacked


def summary(verdicts, stacked, label):
    byn = collections.defaultdict(collections.Counter)
    for (n, e), g in verdicts.items():
        c = byn[n]
        c["graphs"] += 1
        c["stacked"] += stacked[(n, e)]
        if g.get("%dx%d" % (n, n + 1)) is False:
            c["no %dx%d" % (n, n + 1)] += 1
            c["no %dx%d, stacked" % (n, n + 1)] += stacked[(n, e)]
        for grid in ("%dx%d" % (n, n + 2), "%dx%d" % (n + 1, n + 1)):
            c["no or not run %s" % grid] += g.get(grid) is not True
    for n in sorted(byn):
        print(label, "n=%d" % n, ", ".join("%s: %d" % kv for kv in byn[n].items()))


def failures(verdicts, n, only_stacked=None, stacked=None):
    out = []
    for (m, e), g in verdicts.items():
        if m == n and g.get("%dx%d" % (n, n + 1)) is False:
            if only_stacked is None or stacked[(m, e)] == only_stacked:
                out.append(e)
    return out


def graph(e):
    return nx.Graph(tuple(map(int, p.split("-"))) for p in e.split())


B7 = nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
               (2, 6), (3, 4), (3, 6), (4, 5), (4, 6)])


def contains_b7(e):
    return isomorphism.GraphMatcher(graph(e), B7).subgraph_is_monomorphic()


def match(A, B):
    GA = [graph(e) for e in A]
    GB = [graph(e) for e in B]
    used = [False] * len(GB)
    hits = 0
    for g in GA:
        for j, h in enumerate(GB):
            if not used[j] and nx.faster_could_be_isomorphic(g, h) and nx.is_isomorphic(g, h):
                used[j] = True
                hits += 1
                break
    return hits


def main():
    v1, s1 = load(["search1_results.zip"], 1)
    v2, s2 = load(["search2_results.zip", "search2_stacked14.zip"], 2)
    summary(v1, s1, "search1")
    summary(v2, s2, "search2")
    ok = True
    for n in range(7, 14):
        A = failures(v1, n, True, s1)
        B = failures(v2, n)
        hits = match(A, B)
        print("n=%d: stacked failures on %dx%d: search1 %d, search2 %d, matched up to isomorphism %d"
              % (n, n, n + 1, len(A), len(B), hits))
        ok &= hits == len(A) == len(B)
    for n in range(7, 15):
        F = failures(v2, n)
        print("n=%d: stacked failures (search2) %d, without a subgraph B7 %d"
              % (n, len(F), sum(not contains_b7(e) for e in F)))
    for n in range(7, 13):
        F = failures(v1, n, False, s1)
        print("n=%d: failures that are not stacked (search1) %d, without a subgraph B7 %d"
              % (n, len(F), sum(not contains_b7(e) for e in F)))
    for n in (11, 12):
        for e in failures(v1, n, False, s1):
            print("n=%d, not stacked, no drawing on %dx%d: %s" % (n, n, n + 1, e))
    print("RESULT:", "matching complete" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
