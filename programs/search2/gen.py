"""Generate all stacked triangulations (Apollonian networks, planar 3-trees) on n vertices
up to isomorphism, as combinatorial maps (rotation systems).

Method: start from a triangle (2 faces), repeatedly stack a vertex into one face (one face per
automorphism orbit), canonicalise each result with a Weinberg-style BFS code minimised over all
start darts and both orientations (3-connected planar graphs have a unique embedding up to mirror,
Whitney), and keep one representative per code.

Usage: python gen.py NMAX OUTDIR      -> writes OUTDIR/stacked_<n>.json for 4 <= n <= NMAX
"""
import json
import os
import sys


def faces_of(rot):
    """Oriented faces (a,b,c): in rot[a], c follows b cyclically. Normalised so a is minimal."""
    fs = set()
    for a, r in enumerate(rot):
        d = len(r)
        for i in range(d):
            b, c = r[i], r[(i + 1) % d]
            t = (a, b, c)
            m = t.index(min(t))
            fs.add(t[m:] + t[:m])
    return sorted(fs)


def stack(rot, face):
    a, b, c = face
    v = len(rot)
    rot = [list(r) for r in rot]
    for x, after in ((a, b), (b, c), (c, a)):
        r = rot[x]
        r.insert(r.index(after) + 1, v)
    rot.append([a, b, c])
    return rot


def code_from(rot, u, v, s):
    n = len(rot)
    lab = [-1] * n
    ref = [-1] * n
    lab[u] = 0
    ref[u] = v
    order = [u]
    out = []
    nxt = 1
    i = 0
    while i < len(order):
        x = order[i]
        i += 1
        r = rot[x]
        d = len(r)
        j = r.index(ref[x])
        for t in range(d):
            y = r[(j + s * t) % d]
            if lab[y] < 0:
                lab[y] = nxt
                nxt += 1
                ref[y] = x
                order.append(y)
            out.append(lab[y])
        out.append(-1)
    return tuple(out), lab


def canon(rot):
    deg = [len(r) for r in rot]
    pairs = [(deg[u], deg[v], u, v) for u in range(len(rot)) for v in rot[u]]
    mn = min((p[0], p[1]) for p in pairs)
    best = None
    labs = []
    for du, dv, u, v in pairs:
        if (du, dv) != mn:
            continue
        for s in (1, -1):
            c, lab = code_from(rot, u, v, s)
            if best is None or c < best:
                best, labs = c, [(lab, s)]
            elif c == best:
                labs.append((lab, s))
    lab0, s0 = labs[0]
    n = len(rot)
    inv0 = [0] * n
    for x in range(n):
        inv0[lab0[x]] = x
    crot = [None] * n
    for x in range(n):
        r = [lab0[y] for y in rot[x]]
        if s0 == -1:
            r.reverse()
        crot[lab0[x]] = r
    autos = [[lab[inv0[L]] for L in range(n)] for lab, s in labs]
    return best, crot, autos


def info(crot, autos):
    n = len(crot)
    faces = faces_of(crot)
    seen = set()
    reps = []
    for f in faces:
        key = frozenset(f)
        if key in seen:
            continue
        reps.append(f)
        for phi in autos:
            seen.add(frozenset(phi[x] for x in f))
    edges = sorted({(min(a, b), max(a, b)) for a in range(n) for b in crot[a]})
    return {"n": n, "rot": crot, "edges": edges, "faces": faces, "face_reps": reps,
            "aut": len(autos)}


def main():
    nmax = int(sys.argv[1])
    outdir = sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    tri = [[1, 2], [2, 0], [0, 1]]
    cur = {}
    c, crot, autos = canon(stack(tri, (0, 1, 2)))
    cur[c] = info(crot, autos)
    for n in range(4, nmax + 1):
        if n > 4:
            nxt = {}
            for g in cur.values():
                for f in g["face_reps"]:
                    c, crot, autos = canon(stack(g["rot"], tuple(f)))
                    if c not in nxt:
                        nxt[c] = info(crot, autos)
            cur = nxt
        gs = [cur[k] for k in sorted(cur)]
        for i, g in enumerate(gs):
            g["id"] = "S%d_%d" % (n, i)
        with open(os.path.join(outdir, "stacked_%d.json" % n), "w") as fh:
            json.dump(gs, fh)
        print(n, len(gs), flush=True)


if __name__ == "__main__":
    main()
