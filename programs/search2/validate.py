"""Validation of the search and the checker.

Usage: python validate.py GRAPHDIR [NMAX_CROSS]
  1. B7 (K4 + a vertex stacked into three of its four faces): no drawing on 7x8 and 8x7,
     a drawing on 7x9 (also reports 8x8).
  2. K4 stacked into all four faces (8 vertices): no drawing on 8x9 (and 9x8).
  3. The checker rejects damaged drawings (crossing edges, shared row, shared column,
     vertex on an edge, point off the grid).
  4. Cross-check: for every stacked triangulation with n <= NMAX_CROSS (default 7) and grids
     n x n, n x (n+1), (n+1) x n, n x (n+2), (n+1) x (n+1), the containment search and the
     independent brute-force crossing search (brute.py) must agree.
"""
import json
import os
import sys
import time

import gen
from brute import brute
from ndg import decide, verify_drawing


def build(stackings):
    """Start from K4 with outer triangle 0,1,2 and centre 3; stack new vertices into the given
    faces (triples of existing vertices, in the orientation listed by gen.faces_of)."""
    rot = gen.stack([[1, 2], [2, 0], [0, 1]], (0, 1, 2))
    for f in stackings:
        fs = {frozenset(t): t for t in gen.faces_of(rot)}
        rot = gen.stack(rot, fs[frozenset(f)])
    c, crot, autos = gen.canon(rot)
    g = gen.info(crot, autos)
    g["id"] = "test"
    return g


def check(name, got, want):
    flag = "OK " if got == want else "FAIL"
    print("%s %s: got %s, expected %s" % (flag, name, got, want), flush=True)
    return got == want


def main():
    gdir = sys.argv[1]
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    allok = True
    # B7: K4 with a vertex stacked into three of its faces; K8: into all four
    B7 = build([(0, 1, 3), (1, 2, 3), (0, 2, 3)])
    K8 = build([(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)])
    assert B7["n"] == 7 and K8["n"] == 8
    # B7 must be K4 plus three degree-3 vertices on three distinct faces of the K4
    degs = sorted(len(r) for r in B7["rot"])
    print("B7 degree sequence", degs, "edges", B7["edges"])
    print("K8 degree sequence", sorted(len(r) for r in K8["rot"]), "edges", K8["edges"])
    witness = {}
    for (g, gname, W, H, want) in [(B7, "B7", 7, 8, "no"), (B7, "B7", 8, 7, "no"),
                                   (B7, "B7", 7, 9, "yes"), (B7, "B7", 8, 8, None),
                                   (K8, "K4+4", 8, 9, "no"), (K8, "K4+4", 9, 8, "no")]:
        t = time.time()
        v, coords, nodes = decide(g, W, H, 10 ** 9)
        vb, cb, nb = brute(g["n"], g["edges"], W, H)
        if coords:
            witness[(gname, W, H)] = coords
        msg = "%s %dx%d containment=%s (%d nodes) brute=%s (%d nodes) %.1fs witness=%s" % (
            gname, W, H, v, nodes, vb, nb, time.time() - t, coords)
        print(msg, flush=True)
        if cb:
            ok, why = verify_drawing(g["n"], g["edges"], cb, W, H)
            allok &= check("brute witness valid", ok, True)
        allok &= check("containment and brute agree", v, vb)
        if want:
            allok &= check("%s %dx%d" % (gname, W, H), v, want)
    # damaged drawings
    g = B7
    good = witness[("B7", 7, 9)]
    allok &= check("checker accepts witness", verify_drawing(7, g["edges"], good, 7, 9)[0], True)
    # shared row: move vertex 0 to the row of vertex 1, keeping its column
    bad = list(good)
    bad[0] = (good[0][0], good[1][1])
    r = verify_drawing(7, g["edges"], bad, 7, 9)
    allok &= check("shared row rejected (%s)" % r[1], r[0], False)
    bad = list(good)
    bad[0] = (good[1][0], good[0][1])
    r = verify_drawing(7, g["edges"], bad, 7, 9)
    allok &= check("shared column rejected (%s)" % r[1], r[0], False)
    # crossing: swap the two coordinates of an inner degree-3 vertex with an outer vertex
    found_cross = False
    for i in range(7):
        for j in range(i + 1, 7):
            bad = list(good)
            bad[i], bad[j] = bad[j], bad[i]
            ok, why = verify_drawing(7, g["edges"], bad, 7, 9)
            if not ok and "cross" in why:
                found_cross = True
                print("   damaged by swapping vertices %d,%d: %s" % (i, j, why))
                break
        if found_cross:
            break
    allok &= check("crossing drawing rejected", found_cross, True)
    # hand-made crossing: K4 drawn as convex quadrilateral (diagonals cross)
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    r = verify_drawing(4, k4, [(0, 1), (1, 3), (3, 2), (2, 0)], 4, 4)
    allok &= check("K4 convex position rejected (%s)" % r[1], r[0], False)
    r = verify_drawing(4, k4, [(0, 0), (4, 1), (1, 4), (2, 2)], 5, 5)
    allok &= check("K4 with centre inside accepted", r[0], True)
    r = verify_drawing(3, [(0, 1), (1, 2), (0, 2)], [(0, 0), (1, 1), (2, 2)], 3, 3)
    allok &= check("vertex on edge rejected (%s)" % r[1], r[0], False)
    r = verify_drawing(3, [(0, 1), (1, 2), (0, 2)], [(0, 0), (1, 2), (3, 1)], 3, 3)
    allok &= check("off-grid rejected (%s)" % r[1], r[0], False)
    # cross-check on all small stacked triangulations
    for n in range(4, nmax + 1):
        gs = json.load(open(os.path.join(gdir, "stacked_%d.json" % n)))
        for g in gs:
            for (W, H) in [(n, n), (n, n + 1), (n + 1, n), (n, n + 2), (n + 1, n + 1)]:
                t = time.time()
                v, coords, nodes = decide(g, W, H, 10 ** 9)
                vb, cb, nb = brute(g["n"], g["edges"], W, H)
                if cb:
                    allok &= verify_drawing(n, g["edges"], cb, W, H)[0]
                print("cross %s %dx%d containment=%s(%d) brute=%s(%d) %.1fs" % (
                    g["id"], W, H, v, nodes, vb, nb, time.time() - t), flush=True)
                allok &= check("agree", v, vb)
    print("ALL OK" if allok else "SOME CHECK FAILED")


if __name__ == "__main__":
    main()
