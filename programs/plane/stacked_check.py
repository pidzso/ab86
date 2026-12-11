"""P_n^3 is a stacked triangulation: (1) search-1 tri_from_edges + is_stacked; (2) search-2 decompose
succeeds from every face (a unique common neighbour of the three corners at every level);
(3) by definition: removing vertices n-1, n-2, ..., 4 in turn, each has degree 3 at removal and
its three neighbours form a triangle, ending at K4.
Usage: python stacked_check.py [GRAPHDIR]   (default: graphs/ next to this file, written by graphs.py)"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "search1")); sys.path.insert(0, os.path.join(HERE, "..", "search2"))
import gridsearch as gs, ndg
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "graphs")
for n in range(6, 16):
    g = json.load(open(os.path.join(D, "P%dfree.json" % n)))[0]
    E = [tuple(e) for e in g["edges"]]
    T = gs.tri_from_edges(n, E)
    s1 = gs.is_stacked(T)
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    ok2 = True
    for f in g["faces"]:
        try:
            ndg.decompose(adj, *f, set(range(n)) - set(f))
        except AssertionError:
            ok2 = False
    A = [set(s) for s in adj]; ok3 = True
    for v in range(n - 1, 3, -1):
        nb = A[v]
        ok3 &= len(nb) == 3 and all(y in A[x] for x in nb for y in nb if x != y)
        for u in nb: A[u].discard(v)
        A[v] = set()
    ok3 &= all(len(A[v]) == 3 for v in range(4))
    print("P%d: edges %d (3n-6 = %d), search-1 is_stacked %s, search-2 decompose from all %d faces %s, peeling %s"
          % (n, len(E), 3 * n - 6, s1, len(g["faces"]), ok2, ok3))
