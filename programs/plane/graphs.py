"""Plane-graph inputs in the JSON format of ../search2/gen.py: a list of {id, n, edges, faces,
face_reps}. face_reps holds the one fixed outer face; this is the only change search-2 needs to
decide the plane (outer face fixed) question instead of the planar one.

Families:
  P<n>   cube of the path, vertices 0..n-1, edges {j-d, j}, d in {1,2,3}; outer face {0,1,2}
  A3_f<i> Apollonian network A_3 (16 vertices), one entry per Aut(A_3)-orbit of faces
  P<n>free  P_n^3 with face_reps = one face per Aut-orbit (planar question, outer face free)

Usage: python graphs.py OUTDIR
"""
import json
import os
import sys

import networkx as nx
from networkx.algorithms import isomorphism


def p3(n):
    return sorted({(j - d, j) for j in range(n) for d in (1, 2, 3) if j - d >= 0})


def apollonian(d):
    E = {(0, 1), (0, 2), (1, 2)}
    inner = [(0, 1, 2)]
    nxt = 3
    for _ in range(d):
        new = []
        for (a, b, c) in inner:
            v = nxt
            nxt += 1
            E |= {(a, v), (b, v), (c, v)}
            new += [(a, b, v), (b, c, v), (a, c, v)]
        inner = new
    return sorted(tuple(sorted(e)) for e in E)


def nested_triangles(k, diag):
    U = lambda i: 3 * i
    Vv = lambda i: 3 * i + 1
    W = lambda i: 3 * i + 2
    E = set()
    for i in range(k):
        E |= {(U(i), Vv(i)), (Vv(i), W(i)), (U(i), W(i))}
    for i in range(k - 1):
        E |= {(U(i), U(i + 1)), (Vv(i), Vv(i + 1)), (W(i), W(i + 1))}
        for q, (P, Q) in enumerate([(U, Vv), (Vv, W), (W, U)]):
            if diag[i][q] == 0:
                E.add((P(i), Q(i + 1)))
            else:
                E.add((Q(i), P(i + 1)))
    return sorted(tuple(sorted(e)) for e in E)


def faces_of(edges):
    """Facial triangles = non-separating triangles (triangulations, n >= 4)."""
    G = nx.Graph(edges)
    n = G.number_of_nodes()
    out = []
    for a, b, c in (t for t in nx.enumerate_all_cliques(G) if len(t) == 3):
        H = G.subgraph(set(G) - {a, b, c})
        if nx.is_connected(H):
            out.append(tuple(sorted((a, b, c))))
    assert len(out) == 2 * n - 4, (len(out), n)
    return sorted(out)


def face_orbit_reps(edges, faces):
    G = nx.Graph(edges)
    autos = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    reps, seen = [], set()
    for f in faces:
        if frozenset(f) in seen:
            continue
        seen |= {frozenset(a[v] for v in f) for a in autos}
        reps.append(f)
    return reps, len(autos)


def entry(gid, edges, face_reps):
    n = 1 + max(v for e in edges for v in e)
    faces = faces_of(edges)
    for f in face_reps:
        assert tuple(sorted(f)) in faces, (gid, f)
    return {"id": gid, "n": n, "edges": [list(e) for e in edges], "faces": [list(f) for f in faces],
            "face_reps": [list(f) for f in face_reps]}


def main(out):
    os.makedirs(out, exist_ok=True)
    for n in range(6, 16):
        E = p3(n)
        with open(os.path.join(out, "P%d.json" % n), "w") as fh:
            json.dump([entry("P%d" % n, E, [(0, 1, 2)])], fh)
        reps, na = face_orbit_reps(E, faces_of(E))
        with open(os.path.join(out, "P%dfree.json" % n), "w") as fh:
            json.dump([entry("P%dfree" % n, E, reps)], fh)
        print("P%d: |Aut| = %d, face orbits = %d" % (n, na, len(reps)))
    E = apollonian(3)
    reps, na = face_orbit_reps(E, faces_of(E))
    print("A3: n = 16, |Aut| = %d, face orbits = %d: %s" % (na, len(reps), reps))
    with open(os.path.join(out, "A3.json"), "w") as fh:
        json.dump([entry("A3_f%d" % i, E, [f]) for i, f in enumerate(reps)], fh)
    # validation inputs: A_2 = B7 with each face orbit fixed; S_4 (= P_12^3, nested-triangle
    # labelling) with the outer face {0,3,4}, which has a drawing on 12x13, and with {0,1,2}
    # (= the end triangle of P_12^3), which has none
    E = apollonian(2)
    reps, na = face_orbit_reps(E, faces_of(E))
    with open(os.path.join(out, "A2.json"), "w") as fh:
        json.dump([entry("A2_f%d" % i, E, [f]) for i, f in enumerate(reps)], fh)
    S4 = nested_triangles(4, [(0, 0, 1)] * 3)
    assert nx.is_isomorphic(nx.Graph(S4), nx.Graph(p3(12)))
    with open(os.path.join(out, "S4.json"), "w") as fh:
        json.dump([entry("S4_f034", S4, [(0, 3, 4)]), entry("S4_f012", S4, [(0, 1, 2)])], fh)


if __name__ == "__main__":
    main(sys.argv[1])
