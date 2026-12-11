#!/usr/bin/env python3
"""gridsearch.py -- search program 1: non-aligned drawings of triangulations on small grids.

Exhaustive search, in exact integer arithmetic, for planar straight-line
non-aligned drawings of triangulations on small grids.

A drawing on a grid with W columns and H rows places vertex v at an integer
point (x_v, y_v), 0 <= x_v < W, 0 <= y_v < H, all x_v distinct, all y_v
distinct, such that two edges meet only in a common endpoint and no vertex lies
on an edge it does not belong to (the definition used in b7_check.py).

Subcommands (see README.md):
  validate                 the validation tests; exit status 0 iff all pass
  run   --family F --n N   search one family and write one CSV line per (graph, grid)
  verify CSV               re-check every witness in a CSV against the definition

Method.  A triangulation (n >= 4) is 3-connected, so its embedding on the sphere
is unique up to reflection.  In every drawing the outer face is some face F, the
three vertices of F are the convex hull and every other face is a triangle whose
orientation agrees with the rotation system (or with its mirror image).  The
search fixes the rotation system R of the input (a drawing inducing the mirror of
R becomes one inducing R under x -> W-1-x), tries every face F as the outer face
up to automorphisms of G, every placement of F on the grid, and then places the
inner vertices by backtracking with forward checking: when a vertex is placed, the
row and column it uses are removed from every unplaced vertex, and every face with
two placed vertices restricts its third vertex to an open half-plane.  These are
necessary conditions only; every complete placement is checked against the full
definition (is_drawing) before it is reported, so a reported drawing is a drawing,
and "none" means that no placement satisfies the necessary conditions.

Symmetry used (switch off with --nosym): face orbits under Aut(G) including
reflections; translation (the drawing touches column 0 and row 0); the rotations
of the bounding box of the outer face by 180 degrees (and by 90 degrees on square
grids), which preserve orientation: only the placement of F that is
lexicographically smallest in its orbit is tried.
"""
import argparse
import csv
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


# ===================================================================== geometry
# copied from b7_check.py (exact integers)
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    return (orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def sgn(v):
    return (v > 0) - (v < 0)


def segments_meet(a, b, c, d):
    o1, o2 = sgn(orient(a, b, c)), sgn(orient(a, b, d))
    o3, o4 = sgn(orient(c, d, a)), sgn(orient(c, d, b))
    if o1 == 0 and o2 == 0:
        return on_segment(a, b, c) or on_segment(a, b, d) or on_segment(c, d, a) or on_segment(c, d, b)
    return o1 * o2 <= 0 and o3 * o4 <= 0


def is_drawing(pts, edges, W, H):
    """Check the definition directly. Returns (ok, reason)."""
    n = len(pts)
    for (x, y) in pts:
        if not (0 <= x < W and 0 <= y < H):
            return False, "point outside the grid"
    if len({p[0] for p in pts}) < n or len({p[1] for p in pts}) < n:
        return False, "two vertices share a row or a column"
    for (u, v) in edges:
        for w in range(n):
            if w not in (u, v) and on_segment(pts[u], pts[v], pts[w]):
                return False, "vertex %d lies on edge %d-%d" % (w, u, v)
    for (e, f) in itertools.combinations(edges, 2):
        if set(e) & set(f):
            continue
        if segments_meet(pts[e[0]], pts[e[1]], pts[f[0]], pts[f[1]]):
            return False, "edges %d-%d and %d-%d meet" % (e + f)
    return True, "valid"


# =============================================================== triangulations
class NotATriangulation(ValueError):
    pass


class Tri:
    """A triangulation of the sphere given by consistently oriented faces."""

    def __init__(self, n, faces, check=True):
        self.n = n
        self.faces = [tuple(f) for f in faces]
        if check:
            self.validate()
        succ = [dict() for _ in range(n)]
        for (a, b, c) in self.faces:
            for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
                succ[y][z] = x
        self.succ = succ
        self.pred = [{w: u for u, w in s.items()} for s in succ]

    def validate(self):
        n, F = self.n, self.faces
        if n < 4:
            raise NotATriangulation("fewer than 4 vertices")
        if len(F) != 2 * n - 4:
            raise NotATriangulation("%d faces, expected 2n-4 = %d" % (len(F), 2 * n - 4))
        darts = {}
        for f in F:
            if len(f) != 3 or len(set(f)) != 3 or not all(0 <= v < n for v in f):
                raise NotATriangulation("bad face %r" % (f,))
            for (x, y) in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])):
                if (x, y) in darts:
                    raise NotATriangulation("directed edge %d->%d in two faces" % (x, y))
                darts[x, y] = f
        for (x, y) in darts:
            if (y, x) not in darts:
                raise NotATriangulation("edge %d-%d lies in only one face" % (x, y))
        E = len(darts) // 2
        if E != 3 * n - 6:
            raise NotATriangulation("%d edges, expected 3n-6" % E)
        if n - E + len(F) != 2:
            raise NotATriangulation("Euler characteristic is not 2")
        succ = [dict() for _ in range(n)]
        for (a, b, c) in F:
            for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
                succ[y][z] = x
        for v in range(n):
            nb = succ[v]
            if len(nb) < 3:
                raise NotATriangulation("vertex %d has degree %d" % (v, len(nb)))
            start = next(iter(nb))
            u, steps = start, 0
            while True:
                if u not in nb:
                    raise NotATriangulation("rotation at %d is broken" % v)
                u = nb[u]
                steps += 1
                if u == start:
                    break
                if steps > len(nb):
                    raise NotATriangulation("rotation at %d is not a cycle" % v)
            if steps != len(nb) or set(nb.values()) != set(nb):
                raise NotATriangulation("the link of vertex %d is not one cycle" % v)
        seen, stack = {0}, [0]
        while stack:
            v = stack.pop()
            for u in succ[v]:
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
        if len(seen) != n:
            raise NotATriangulation("not connected")

    def edges(self):
        return sorted({tuple(sorted((x, y))) for f in self.faces
                       for (x, y) in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})

    def mirror(self):
        return Tri(self.n, [(a, c, b) for (a, b, c) in self.faces], check=False)


def tri_from_edges(n, edges):
    """Build the (unique up to reflection) embedding of a triangulation from an
    edge list; raises NotATriangulation if the input is not one."""
    E = set()
    for (u, v) in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise NotATriangulation("bad edge %r" % ((u, v),))
        E.add((min(u, v), max(u, v)))
    if len(E) != len(edges):
        raise NotATriangulation("repeated edge")
    if len(E) != 3 * n - 6:
        raise NotATriangulation("%d edges, expected 3n-6 = %d" % (len(E), 3 * n - 6))
    A = [set() for _ in range(n)]
    for (u, v) in E:
        A[u].add(v)
        A[v].add(u)
    tris = [t for t in itertools.combinations(range(n), 3)
            if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]

    def nonseparating(t):
        rest = [v for v in range(n) if v not in t]
        if not rest:
            return True
        seen, stack = {rest[0]}, [rest[0]]
        while stack:
            v = stack.pop()
            for u in A[v]:
                if u not in t and u not in seen:
                    seen.add(u)
                    stack.append(u)
        return len(seen) == len(rest)

    faces = [t for t in tris if nonseparating(t)]
    if len(faces) != 2 * n - 4:
        raise NotATriangulation("%d facial triangles, expected 2n-4" % len(faces))
    by_edge = {}
    for f in faces:
        for e in itertools.combinations(f, 2):
            by_edge.setdefault(e, []).append(f)
    if set(by_edge) != E or any(len(l) != 2 for l in by_edge.values()):
        raise NotATriangulation("some edge does not lie in exactly two facial triangles")
    oriented = {faces[0]: faces[0]}
    queue = [faces[0]]
    while queue:
        f = queue.pop()
        a, b, c = oriented[f]
        for (x, y) in ((a, b), (b, c), (c, a)):
            g = [h for h in by_edge[tuple(sorted((x, y)))] if h != f][0]
            w = [v for v in g if v not in (x, y)][0]
            og = (y, x, w)
            if g in oriented:
                h = oriented[g]
                if og not in ((h[0], h[1], h[2]), (h[1], h[2], h[0]), (h[2], h[0], h[1])):
                    raise NotATriangulation("the facial triangles cannot be oriented consistently")
            else:
                oriented[g] = og
                queue.append(g)
    if len(oriented) != len(faces):
        raise NotATriangulation("face graph not connected")
    T = Tri(n, list(oriented.values()))
    if set(T.edges()) != E:
        raise NotATriangulation("edge set changed")
    return T


def _traverse(T, v0, w0, nxt):
    label = {v0: 0}
    order = [v0]
    first = {v0: w0}
    code = []
    i = 0
    while i < len(order):
        v = order[i]
        u = first[v]
        nv = nxt[v]
        for _ in range(len(nv)):
            if u not in label:
                label[u] = len(order)
                order.append(u)
                first[u] = v
            code.append(label[u])
            u = nv[u]
        code.append(-1)
        i += 1
    return tuple(code), order


def canon(T):
    """Canonical code of the graph (min over traversals from a canonical set of
    flags, both orientations), the canonical order of the vertices and the list of
    all optimal orders (one per automorphism, reflections included)."""
    deg = [len(s) for s in T.succ]
    darts = [(u, v) for u in range(T.n) for v in T.succ[u]]
    key = max((deg[u], deg[v]) for (u, v) in darts)
    best, orders = None, []
    for (u, v) in darts:
        if (deg[u], deg[v]) != key:
            continue
        for nxt in (T.succ, T.pred):
            code, order = _traverse(T, u, v, nxt)
            if best is None or code < best:
                best, orders = code, [order]
            elif code == best:
                orders.append(order)
    return best, orders


def face_orbit_reps(T, orders):
    base = orders[0]
    maps = []
    for o in orders:
        m = [0] * T.n
        for i, v in enumerate(o):
            m[v] = base[i]
        maps.append(m)
    keyf = {frozenset(f): f for f in T.faces}
    parent = {k: k for k in keyf}

    def find(k):
        while parent[k] != k:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    for m in maps:
        for k in keyf:
            img = frozenset(m[v] for v in k)
            a, b = find(k), find(img)
            if a != b:
                parent[a] = b
    reps = {}
    for f in T.faces:
        r = find(frozenset(f))
        reps.setdefault(r, f)
    return list(reps.values())


def graph6(n, edges):
    bits = []
    S = set(edges)
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in S else 0)
    while len(bits) % 6:
        bits.append(0)
    s = chr(n + 63)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = 2 * v + b
        s += chr(v + 63)
    return s


def canonical_edges(T, order):
    lab = {v: i for i, v in enumerate(order)}
    return sorted(tuple(sorted((lab[u], lab[v]))) for (u, v) in T.edges())


def is_stacked(T):
    A = [set(s) for s in T.succ]
    alive = set(range(T.n))
    changed = True
    while len(alive) > 4 and changed:
        changed = False
        for v in list(alive):
            if len(A[v]) == 3:
                for u in A[v]:
                    A[u].discard(v)
                A[v] = set()
                alive.discard(v)
                changed = True
                break
    return len(alive) == 4


K4_FACES = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]


def stack_into(T, f):
    a, b, c = f
    d = T.n
    faces = [g for g in T.faces if g != f] + [(a, b, d), (b, c, d), (c, a, d)]
    return Tri(T.n + 1, faces, check=False)


def flip(T, u, v):
    """Flip edge uv; None if the result is not simple."""
    fu = fv = None
    for f in T.faces:
        rots = ((f[0], f[1], f[2]), (f[1], f[2], f[0]), (f[2], f[0], f[1]))
        for r in rots:
            if r[0] == u and r[1] == v:
                fu = (f, r[2])
            if r[0] == v and r[1] == u:
                fv = (f, r[2])
    a, b = fu[1], fv[1]
    if b in T.succ[a]:
        return None
    faces = [g for g in T.faces if g not in (fu[0], fv[0])] + [(a, u, b), (b, v, a)]
    return Tri(T.n, faces, check=False)


def gen_stacked(nmax, log=None):
    """Stacked triangulations by number of vertices: {n: [(code, T, orders)]}."""
    T = Tri(4, K4_FACES)
    c, o = canon(T)
    levels = {4: [(c, T, o)]}
    for n in range(5, nmax + 1):
        seen = {}
        for (_, T, o) in levels[n - 1]:
            for f in face_orbit_reps(T, o):
                U = stack_into(T, f)
                cu, ou = canon(U)
                if cu not in seen:
                    seen[cu] = (cu, U, ou)
        levels[n] = [seen[k] for k in sorted(seen)]
        if log:
            log("stacked n=%d: %d" % (n, len(levels[n])))
    return levels


def gen_all(n, log=None):
    """All triangulations with n vertices, by breadth-first search over edge flips
    (the flip graph is connected, Wagner 1936)."""
    T = Tri(4, K4_FACES)
    while T.n < n:
        T = stack_into(T, T.faces[-1])
    c, o = canon(T)
    seen = {c: (c, T, o)}
    queue = [c]
    while queue:
        c = queue.pop()
        T = seen[c][1]
        for (u, v) in T.edges():
            U = flip(T, u, v)
            if U is None:
                continue
            cu, ou = canon(U)
            if cu not in seen:
                seen[cu] = (cu, U, ou)
                queue.append(cu)
    out = [seen[k] for k in sorted(seen)]
    if log:
        log("all triangulations n=%d: %d" % (n, len(out)))
    return out


# ======================================================================== grid
class Grid:
    def __init__(self, W, H):
        import numpy as np
        self.W, self.H = W, H
        N = W * H
        self.N = N
        X = np.repeat(np.arange(W, dtype=np.int64), H)
        Y = np.tile(np.arange(H, dtype=np.int64), W)
        self.P = [(int(X[i]), int(Y[i])) for i in range(N)]
        hp = []
        for p in range(N):
            dx = X - X[p]
            dy = Y - Y[p]
            O = dx[:, None] * dy[None, :] - dy[:, None] * dx[None, :]   # O[q, r] = orient(p, q, r)
            B = np.packbits(O > 0, axis=1, bitorder="little")
            hp.append([int.from_bytes(B[q].tobytes(), "little") for q in range(N)])
        self.Hpos = hp
        self.col = [sum(1 << (x * H + y) for y in range(H)) for x in range(W)]
        self.row = [sum(1 << (x * H + y) for x in range(W)) for y in range(H)]
        self.kill = [self.col[x] | self.row[y] for (x, y) in self.P]
        self.notkill = [~k for k in self.kill]
        self._outer = {}

    def bits(self, m):
        out = []
        while m:
            low = m & -m
            out.append(low.bit_length() - 1)
            m ^= low
        return out

    def matching(self, mask, need):
        """Largest set of cells of mask with distinct rows and columns >= need?"""
        H = self.H
        adj = []
        for x in range(self.W):
            m = mask & self.col[x]
            if m:
                adj.append([c - x * H for c in self.bits(m)])
        if len(adj) < need:
            return False
        match = {}

        def aug(i, seen):
            for y in adj[i]:
                if y in seen:
                    continue
                seen.add(y)
                if y not in match or aug(match[y], seen):
                    match[y] = i
                    return True
            return False

        size = 0
        for i in range(len(adj)):
            if aug(i, set()):
                size += 1
        return size >= need

    def outer_placements(self, n, sym):
        """Labelled placements (pa, pb, pc, interior) of an outer face (a, b, c),
        which must be drawn clockwise (orient < 0).  interior: cells strictly inside,
        minus the rows and columns of the three corners.  With sym: translation
        normalised (min x = min y = 0) and one placement per orbit of the bounding-box
        rotations."""
        key = (n, sym)
        if key in self._outer:
            return self._outer[key]
        W, H, P = self.W, self.H, self.P
        out = []
        for (x1, x2, x3) in itertools.combinations(range(W), 3):
            if sym and x1 != 0:
                continue
            if W == n and (x1 != 0 or x3 != W - 1):
                continue
            if x3 - x1 - 2 < n - 3:
                continue
            for ys in itertools.permutations(range(H), 3):
                lo, hi = min(ys), max(ys)
                if sym and lo != 0:
                    continue
                if H == n and (lo != 0 or hi != H - 1):
                    continue
                if hi - lo - 2 < n - 3:
                    continue
                A, B, C = (x1, ys[0]), (x2, ys[1]), (x3, ys[2])
                o = orient(A, B, C)
                if o == 0:
                    continue
                if o > 0:
                    B, C = C, B
                ia, ib, ic = A[0] * H + A[1], B[0] * H + B[1], C[0] * H + C[1]
                # (A, B, C) is clockwise, so (A, C, B) is counterclockwise
                inter = self.Hpos[ia][ic] & self.Hpos[ic][ib] & self.Hpos[ib][ia]
                inter &= ~(self.kill[ia] | self.kill[ib] | self.kill[ic])
                if not self.matching(inter, n - 3):
                    continue
                for (p, q, r) in ((ia, ib, ic), (ib, ic, ia), (ic, ia, ib)):
                    if sym and not self._minimal(p, q, r):
                        continue
                    out.append((p, q, r, inter))
        self._outer[key] = out
        return out

    def _minimal(self, p, q, r):
        pts = [self.P[p], self.P[q], self.P[r]]
        X = max(t[0] for t in pts)
        Y = max(t[1] for t in pts)
        imgs = [[(X - x, Y - y) for (x, y) in pts]]
        if self.W == self.H:
            imgs.append([(Y - y, x) for (x, y) in pts])
            imgs.append([(y, X - x) for (x, y) in pts])
        return all(pts < im for im in imgs)


# ====================================================================== search
def left_sets(T, F, faces_only=False):
    """For the outer face F and every directed edge (a, b): the set L(a->b) of
    vertices that lie strictly to the left of the line from a to b in every drawing
    that induces the rotation system of T with outer face F.  If (a, b, c) is a
    3-cycle whose left side (in the rotation system) does not contain the face F,
    the left side is the bounded side, so the triangle abc is drawn counterclockwise
    and c and every vertex on that side lie strictly to the left of ab.  L(a->b) is
    the union over all such c."""
    n, succ = T.n, T.succ
    Fset = set(F)
    nbr = [set(s) for s in succ]
    L = {}
    for a in range(n):
        for b in succ[a]:
            best = set()
            for c in nbr[a] & nbr[b]:
                tri = {a, b, c}
                seeds = []
                u = succ[b][c]
                while u != a:
                    seeds.append(u)
                    u = succ[b][u]
                if not seeds:                      # (a, b, c) is a face
                    if tri == Fset:
                        continue                   # its left side is the outer face
                    region = set()
                elif faces_only:                   # weaker propagation, for cross-checks:
                    continue                       # only the third vertex of each face
                else:
                    region = set(seeds)
                    stack = list(seeds)
                    while stack:
                        x = stack.pop()
                        for y in nbr[x]:
                            if y not in tri and y not in region:
                                region.add(y)
                                stack.append(y)
                    if (Fset - tri) & region:
                        continue                   # the left side contains F
                region.add(c)
                best |= region
            L[a, b] = best
    return L


class Searcher:
    force = False
    subset = True
    subset_max = 1 << 30      # subset checks only for sets with at most this many unplaced vertices
    faces_only = False

    def __init__(self, T, grid):
        self.T, self.g = T, grid
        self.n = T.n
        self.edges = T.edges()

    def run(self, faces_outer, placements, count=False, node_limit=None):
        """Returns dict(found=pts or None, count, nodes, badleaves)."""
        T, g = self.T, self.g
        n = self.n
        st = {"found": None, "count": 0, "nodes": 0, "badleaves": 0}
        Hpos, notkill, colm, rowm = g.Hpos, g.notkill, g.col, g.row
        W, H = g.W, g.H
        Prow = g.P
        edges = self.edges

        FA = [None]
        pos = [-1] * n
        forcing = ((W == n and self.force, colm), (H == n and self.force, rowm))
        subset = self.subset
        smax = self.subset_max
        HM =(1 << H) - 1          # cell index x*H + y: column x is bits x*H .. x*H+H-1
        if True:
            def place(v, p, dom, rest):
                """Restrict the domains of rest after placing v at p; False on wipe-out.
                For every edge vw with w placed: every vertex of L(v->w) lies strictly to
                the left of the line from v to w, every vertex of L(w->v) strictly to the
                left of the line from w to v."""
                nk = notkill[p]
                for u in rest:
                    dom[u] &= nk
                for (w, A, B) in FA[0][v]:
                    pw = pos[w]
                    if pw < 0:
                        continue
                    for (S, h) in ((A, Hpos[p][pw]), (B, Hpos[pw][p])):
                        cnt = 0
                        US = 0
                        for u in S:
                            pu = pos[u]
                            if pu < 0:
                                d = dom[u] & h
                                if not d:
                                    return False
                                dom[u] = d
                                US |= d
                                cnt += 1
                            elif not (h >> pu) & 1:
                                return False
                        if subset and 1 < cnt <= smax and cnt < len(rest):
                            # columns reached (non-empty H-bit chunks) and rows reached
                            # (OR of the chunks) must both number at least cnt
                            t, r, c = US, 0, 0
                            while t:
                                ch = t & HM
                                if ch:
                                    c += 1
                                    r |= ch
                                t >>= H
                            if c < cnt or r.bit_count() < cnt:
                                return False
                U = 0
                for u in rest:
                    d = dom[u]
                    if not d:
                        return False
                    U |= d
                k = len(rest)
                t, r, c = U, 0, 0
                while t:
                    ch = t & HM
                    if ch:
                        c += 1
                        r |= ch
                    t >>= H
                if c < k or r.bit_count() < k:
                    return False
                # when every column (row) must be used, a free column (row) that only one
                # unplaced vertex can reach forces that vertex into it
                for (flag, lines) in forcing:
                    if not flag:
                        continue
                    changed = False
                    for m in lines:
                        if U & m:
                            who = -1
                            for u in rest:
                                if dom[u] & m:
                                    if who >= 0:
                                        who = -2
                                        break
                                    who = u
                            if who >= 0 and dom[who] & ~m:
                                dom[who] &= m
                                changed = True
                    if changed:
                        for u in rest:
                            if not dom[u]:
                                return False
                return True

            def dfs(dom, rest):
                if not rest:
                    pts = [Prow[pos[v]] for v in range(n)]
                    ok, _ = is_drawing(pts, edges, W, H)
                    if ok:
                        st["count"] += 1
                        if st["found"] is None:
                            st["found"] = pts
                        return not count
                    st["badleaves"] += 1
                    return False
                bv, bc = -1, 1 << 30
                for u in rest:
                    c = dom[u].bit_count()
                    if c < bc:
                        bv, bc = u, c
                v = bv
                rest2 = [u for u in rest if u != v]
                m = dom[v]
                while m:
                    low = m & -m
                    p = low.bit_length() - 1
                    m ^= low
                    st["nodes"] += 1
                    nd = dom[:]
                    pos[v] = p
                    if place(v, p, nd, rest2):
                        if dfs(nd, rest2):
                            pos[v] = -1
                            return True
                    pos[v] = -1
                return False

        # face-major order (the order of faces_outer affects only the running time)
        for F in faces_outer:
            fs = set(F)
            L = left_sets(T, F, faces_only=self.faces_only)
            faces_at = [[(w, tuple(sorted(L[v, w])), tuple(sorted(L[w, v]))) for w in sorted(T.succ[v])]
                        for v in range(n)]
            inner = [v for v in range(n) if v not in fs]
            for (pa, pb, pc, inter) in placements:
                FA[0] = faces_at
                a, b, c = F
                st["nodes"] += 1
                dom = [inter] * n
                ok = True
                rest = inner
                pos[a], pos[b], pos[c] = pa, pb, pc     # all three first: the outer
                ok = place(a, pa, dom, rest)            # vertices are never in a domain
                if ok:
                    ok = place(b, pb, dom, rest)
                    if ok:
                        ok = place(c, pc, dom, rest)
                if ok and dfs(dom, rest):
                    pos[a] = pos[b] = pos[c] = -1
                    return st
                pos[a] = pos[b] = pos[c] = -1
        return st


def search(T, orders, W, H, grid=None, sym=True, prefer=()):
    """Decide whether T has a drawing on W columns x H rows.  Returns
    (pts or None, nodes, badleaves).  prefer: vertex sets of faces to try first as
    the outer face (affects only the running time)."""
    g = grid or Grid(W, H)
    faces = face_orbit_reps(T, orders) if sym else list(T.faces)
    deg = [len(s) for s in T.succ]
    pref = set()
    if prefer:
        base = orders[0]
        for o in orders:                      # close the preferred faces under Aut(T)
            m = [0] * T.n
            for i, v in enumerate(o):
                m[v] = base[i]
            for f in prefer:
                pref.add(frozenset(m[v] for v in f))
    faces.sort(key=lambda f: (frozenset(f) not in pref, -(deg[f[0]] + deg[f[1]] + deg[f[2]])))
    pl = g.outer_placements(T.n, sym)
    S = Searcher(T, g)
    st = S.run(faces, pl)
    if st["found"] is None and not sym:
        st2 = Searcher(T.mirror(), g).run(list(T.mirror().faces), pl)
        st["nodes"] += st2["nodes"]
        st["badleaves"] += st2["badleaves"]
        st["found"] = st2["found"]
    return st["found"], st["nodes"], st["badleaves"]


def count_drawings(T, W, H):
    """Number of labelled drawings (no symmetry, no normalisation)."""
    g = Grid(W, H)
    pl = g.outer_placements(T.n, False)
    total, bad, nodes = 0, 0, 0
    for U in (T, T.mirror()):
        st = Searcher(U, g).run(list(U.faces), pl, count=True)
        total += st["count"]
        bad += st["badleaves"]
        nodes += st["nodes"]
    return total, nodes, bad


# ======================================================================== data
B7_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
            (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6)]
B7_DRAWING_7x9 = [(0, 0), (2, 8), (6, 1), (1, 3), (3, 5), (4, 4), (5, 2)]
G8_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3),
            (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 7), (4, 5), (5, 6), (5, 7)]
G9_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6),
            (2, 7), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (6, 7), (6, 8)]
OCTAHEDRON_EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3),
                    (2, 5), (3, 4), (3, 5), (4, 5)]


# ==================================================================== run / CSV
FIELDS = ["family", "n", "gid", "stacked", "graph6", "degseq", "edges", "grid", "W", "H",
          "verdict", "witness", "how", "nodes", "seconds"]


def grids_for(n):
    return [(n, n + 1), (n, n + 2), (n + 1, n + 1)]


_G = {}


def hull_of(pts):
    """Indices of the three points whose triangle strictly contains all others."""
    n = len(pts)
    for tri in itertools.combinations(range(n), 3):
        a, b, c = (pts[i] for i in tri)
        o = sgn(orient(a, b, c))
        if o and all(i in tri or sgn(orient(a, b, pts[i])) == sgn(orient(b, c, pts[i])) == sgn(orient(c, a, pts[i])) == o
                     for i in range(n)):
            return tri
    return None


def load_parent_hulls(paths, n):
    """canonical edge string -> outer face (canonical labels) of the witness on the
    n x (n+1) grid, for the graphs with n vertices in the given CSV files."""
    out = {}
    for path in paths or []:
        for r in csv.DictReader(open(path, newline="")):
            if int(r["n"]) == n and r["grid"] == "%dx%d" % (n, n + 1) and r["witness"]:
                pts = [tuple(map(int, p.split(","))) for p in r["witness"].split(";")]
                h = hull_of(pts)
                if h:
                    out[r["edges"]] = h
    return out


def preferred_faces(T, parents):
    """Outer faces of the witnesses of T minus a degree-3 vertex (read from the
    previous level), as vertex sets of T; used only to order the outer faces."""
    pref = []
    n = T.n
    E = T.edges()
    for v in range(n):
        if len(T.succ[v]) != 3:
            continue
        keep = [u for u in range(n) if u != v]
        new = {u: i for i, u in enumerate(keep)}
        U = tri_from_edges(n - 1, [(new[a], new[b]) for (a, b) in E if v not in (a, b)])
        cu, ou = canon(U)
        key = " ".join("%d-%d" % e for e in canonical_edges(U, ou[0]))
        if key not in parents:
            continue
        for o in ou:                          # every labelling with the canonical code
            f = frozenset(keep[o[i]] for i in parents[key])
            if f not in pref:
                pref.append(f)
    faces = {frozenset(f) for f in T.faces}
    return [f for f in pref if f in faces]


def _worker_init(n, sym, parent_csvs=None, grids=None, stop=False):
    global _G
    _G = {"sym": sym, "grids": {}, "parents": load_parent_hulls(parent_csvs, n - 1),
          "order": grids or grids_for(n), "stop": stop}
    for (W, H) in _G["order"]:
        g = Grid(W, H)
        g.outer_placements(n, sym)
        _G["grids"][W, H] = g


def _work(item):
    family, gid, n, faces = item
    T = Tri(n, faces)
    code, orders = canon(T)
    prefer = preferred_faces(T, _G["parents"]) if _G["parents"] else ()
    order = orders[0]
    ce = canonical_edges(T, order)
    lab = {v: i for i, v in enumerate(order)}
    common = {"family": family, "n": n, "gid": gid, "stacked": int(is_stacked(T)),
              "graph6": graph6(n, ce),
              "degseq": "".join("%x" % d for d in sorted((len(s) for s in T.succ), reverse=True)),
              "edges": " ".join("%d-%d" % e for e in ce)}
    rows = []
    found = []          # (W, H, witness) of the grids decided so far with a drawing
    for (W, H) in _G["order"]:
        g = _G["grids"][W, H]
        t = time.time()
        inh = [(W0, H0, w) for (W0, H0, w) in found if W0 <= W and H0 <= H]
        if inh:          # a drawing on a smaller grid is a drawing on this one
            W0, H0, pts_c = inh[0]
            how, nodes = "inherited:%dx%d" % (W0, H0), 0
        else:
            pts, nodes, bad = search(T, orders, W, H, grid=g, sym=_G["sym"], prefer=prefer)
            if bad:
                raise RuntimeError("orientation-feasible placement that is not a drawing: gid %d" % gid)
            how = "search"
            pts_c = None
            if pts is not None:
                pts_c = [None] * n
                for v in range(n):
                    pts_c[lab[v]] = pts[v]
                found.append((W, H, pts_c))
        if pts_c is not None:
            ok, why = is_drawing(pts_c, ce, W, H)
            if not ok:
                raise RuntimeError("witness check failed for gid %d on %dx%d: %s" % (gid, W, H, why))
        r = dict(common)
        r.update({"grid": "%dx%d" % (W, H), "W": W, "H": H,
                  "verdict": "drawing" if pts_c else "none",
                  "witness": ";".join("%d,%d" % p for p in pts_c) if pts_c else "",
                  "how": how, "nodes": nodes, "seconds": "%.3f" % (time.time() - t)})
        rows.append(r)
        if _G.get("stop") and pts_c is not None:
            break        # --stop-at-drawing: the remaining grids are not decided
    return gid, rows


def cmd_run(args):
    t0 = time.time()
    log = lambda s: print("[%7.1fs] %s" % (time.time() - t0, s), flush=True)
    n = args.n
    if args.family == "stacked":
        graphs = gen_stacked(n, log)[n]
    else:
        graphs = gen_all(n, log)
    items = [(args.family, gid, n, T.faces) for gid, (c, T, o) in enumerate(graphs)]
    if args.limit:
        items = items[:args.limit]
    out = args.out or os.path.join(HERE, "results_%s_n%d.csv" % (args.family, n))
    grids = ([tuple(map(int, s.lower().split("x"))) for s in args.grids.split(",")]
             if args.grids else grids_for(n))
    ng = len(grids)
    done = {}
    tmp = out + ".part"
    if args.fresh:
        if os.path.exists(tmp):
            os.remove(tmp)
    else:
        for path in (out, tmp):               # the final file and an interrupted run
            if os.path.exists(path):
                rows_by = {}
                with open(path, newline="") as f:
                    for r in csv.DictReader(f):
                        rows_by.setdefault(int(r["gid"]), []).append(r)
                for k, v in rows_by.items():
                    complete = len(v) == ng or (args.stop_at_drawing and v[-1]["verdict"] == "drawing")
                    if complete and k not in done:
                        done[k] = v
        log("resuming: %d graphs already done" % len(done))
    todo = [it for it in items if it[1] not in done]
    log("%d graphs, %d to do, %d processes" % (len(items), len(todo), args.procs))
    allrows = {k: v for k, v in done.items()}
    if os.path.exists(tmp):                   # rewrite the part file with complete graphs only
        with open(tmp, "w", newline="") as fp:
            w = csv.DictWriter(fp, fieldnames=FIELDS)
            w.writeheader()
            for gid in sorted(allrows):
                for r in allrows[gid]:
                    w.writerow({k2: r[k2] for k2 in FIELDS})
    with open(tmp, "a", newline="") as fp:
        w = csv.DictWriter(fp, fieldnames=FIELDS)
        if fp.tell() == 0:
            w.writeheader()
        k = 0
        stopped = False
        if args.procs > 1:
            from multiprocessing import Pool
            pool = Pool(args.procs, initializer=_worker_init,
                        initargs=(n, not args.nosym, args.parents, grids, args.stop_at_drawing))
            it = pool.imap_unordered(_work, todo, chunksize=1)
        else:
            _worker_init(n, not args.nosym, args.parents, grids, args.stop_at_drawing)
            it = map(_work, todo)
        for gid, rows in it:
            allrows[gid] = rows
            for r in rows:
                w.writerow(r)
            fp.flush()
            k += 1
            if k % 50 == 0 or rows[0]["verdict"] == "none":
                log("%d/%d done; gid %d: %s" % (k, len(todo), gid,
                                               " ".join("%s:%s" % (r["grid"], r["verdict"]) for r in rows)))
            if args.max_seconds and time.time() - t0 > args.max_seconds:
                log("time limit reached after %d graphs" % k)
                stopped = True
                break
        if args.procs > 1:
            pool.terminate()
    # final file: all completed graphs sorted by gid
    with open(out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        w.writeheader()
        for gid in sorted(allrows):
            for r in allrows[gid]:
                w.writerow({k2: r[k2] for k2 in FIELDS})
    os.remove(tmp)
    summary(out, log)
    log("finished%s" % (" (STOPPED by time limit)" if stopped else ""))


def summary(path, log=print):
    rows = list(csv.DictReader(open(path, newline="")))
    by = {}
    for r in rows:
        by.setdefault((r["family"], int(r["n"]), r["grid"]), []).append(r)
    for key in sorted(by):
        rs = by[key]
        none = [r for r in rs if r["verdict"] == "none"]
        log("%s n=%d grid %s: %d graphs, %d without a drawing (stacked among them: %d), nodes %d"
            % (key[0], key[1], key[2], len(rs), len(none), sum(int(r["stacked"]) for r in none),
               sum(int(r["nodes"]) for r in rs)))
    g = {}
    for r in rows:
        g.setdefault((r["family"], r["n"], r["gid"]), []).append(r)
    def both(k, v):
        n = int(k[1])
        none = {r["grid"] for r in v if r["verdict"] == "none"}
        return {"%dx%d" % (n, n + 2), "%dx%d" % (n + 1, n + 1)} <= none
    allthree = [k for k, v in g.items() if both(k, v)]
    log("graphs with no drawing on both 2n+2 grids n x (n+2) and (n+1) x (n+1): %d" % len(allthree))
    for k in allthree:
        log("  %s  edges %s" % (k, g[k][0]["edges"]))


def cmd_verify(args):
    bad = n_w = n_lines = 0
    for path in args.csv:
        for r in csv.DictReader(open(path, newline="")):
            n_lines += 1
            n = int(r["n"])
            edges = [tuple(map(int, e.split("-"))) for e in r["edges"].split()]
            T = tri_from_edges(n, edges)          # raises if not a triangulation
            if graph6(n, sorted(edges)) != r["graph6"]:
                bad += 1
                print("graph6 mismatch", path, r["gid"])
            if r["witness"]:
                n_w += 1
                pts = [tuple(map(int, p.split(","))) for p in r["witness"].split(";")]
                ok, why = is_drawing(pts, edges, int(r["W"]), int(r["H"]))
                if not ok or r["verdict"] != "drawing":
                    bad += 1
                    print("BAD witness", path, r["gid"], r["grid"], why)
            elif r["verdict"] != "none":
                bad += 1
    print("verify: %d lines, %d witnesses checked against the definition, %d problems" % (n_lines, n_w, bad))
    return 1 if bad else 0


def contains_triangulation(n, edges, small):
    """Does the graph contain the triangulation `small` (k vertices, 3k-6 edges) as a
    subgraph?  A k-vertex subgraph of a planar graph has at most 3k-6 edges, so this
    holds iff some k-subset induces a graph isomorphic to `small`."""
    k = small.n
    target = canon(small)[0]
    A = [set() for _ in range(n)]
    for (u, v) in edges:
        A[u].add(v)
        A[v].add(u)
    for S in itertools.combinations(range(n), k):
        sub = [(i, j) for i in range(k) for j in range(i + 1, k) if S[j] in A[S[i]]]
        if len(sub) != 3 * k - 6:
            continue
        try:
            U = tri_from_edges(k, sub)
        except NotATriangulation:
            continue
        if canon(U)[0] == target:
            return True
    return False


def cmd_analyse(args):
    """For every graph with a 'none' verdict: stacked or not, degree sequence, and
    which of B7, G8, G9 it contains."""
    smalls = [("B7", tri_from_edges(7, B7_EDGES)), ("G8", tri_from_edges(8, G8_EDGES)),
              ("G9", tri_from_edges(9, G9_EDGES))]
    for path in args.csv:
        for r in csv.DictReader(open(path, newline="")):
            if r["verdict"] != "none":
                continue
            n = int(r["n"])
            edges = [tuple(map(int, e.split("-"))) for e in r["edges"].split()]
            has = [nm for (nm, S) in smalls if S.n <= n and contains_triangulation(n, edges, S)]
            print("%s n=%d gid %s grid %s stacked=%s degseq %s contains: %s | graph6 %s | edges %s"
                  % (os.path.basename(path), n, r["gid"], r["grid"], r["stacked"], r["degseq"],
                     ",".join(has) or "-", r["graph6"], r["edges"]), flush=True)
    return 0


def _recheck(item):
    key, n, edges, W, H, faces_only = item
    Searcher.faces_only = faces_only
    t = time.time()
    T = tri_from_edges(n, edges)            # embedding rebuilt from the edge list
    c, o = canon(T)
    pts, nodes, bad = search(T, o, W, H, sym=False)
    return key, pts, nodes, bad, time.time() - t


def cmd_recheck(args):
    """Re-decide every 'none' line (optionally only some grids) without any symmetry
    reduction, from the edge list in the CSV."""
    items = []
    for path in args.csv:
        for r in csv.DictReader(open(path, newline="")):
            if r["verdict"] != "none" or (args.grid and r["grid"] not in args.grid):
                continue
            edges = [tuple(map(int, e.split("-"))) for e in r["edges"].split()]
            items.append(((os.path.basename(path), r["gid"], r["grid"]), int(r["n"]), edges, int(r["W"]), int(r["H"]),
                          args.faces_only))
    print("rechecking %d lines without symmetry reduction%s" % (
        len(items), ", face constraints only" if args.faces_only else ""), flush=True)
    bad_total = 0
    if args.procs > 1 and len(items) > 1:
        from multiprocessing import Pool
        pool = Pool(min(args.procs, 4))
        it = pool.imap_unordered(_recheck, items)
    else:
        it = map(_recheck, items)
    for key, pts, nodes, bad, sec in it:
        agree = pts is None and bad == 0
        bad_total += 0 if agree else 1
        print("  %s gid %s %s: %s (%d nodes, %.0f s)" % (key[0], key[1], key[2],
              "none, agrees" if agree else "DISAGREES: %r" % (pts,), nodes, sec), flush=True)
    print("recheck: %d lines, %d disagreements" % (len(items), bad_total))
    return 1 if bad_total else 0


# ================================================================== validation
def cmd_validate(args):
    results = []
    t0 = time.time()

    def test(name, cond):
        results.append((name, bool(cond)))
        print("  [%s] %s  (%.0f s)" % ("PASS" if cond else "FAIL", name, time.time() - t0), flush=True)

    def guarded(name, fn):
        try:
            fn()
        except Exception as e:
            import traceback
            traceback.print_exc()
            test("%s (raised %s: %s)" % (name, type(e).__name__, e), False)

    B7 = tri_from_edges(7, B7_EDGES)
    G8 = tri_from_edges(8, G8_EDGES)
    G9 = tri_from_edges(9, G9_EDGES)
    OCT = tri_from_edges(6, OCTAHEDRON_EDGES)

    def t_inputs():
        # damaged inputs must be rejected
        cases = {
            "B7 minus edge 0-1": (7, [e for e in B7_EDGES if e != (0, 1)]),
            "B7 with edge 0-1 replaced by 0-5": (7, [e for e in B7_EDGES if e != (0, 1)] + [(0, 5)]),
            "B7 with edge 0-1 repeated": (7, B7_EDGES + [(0, 1)]),
            "K_{3,3} plus 3 edges (non-planar, 12 edges on 6 vertices)":
                (6, [(i, j) for i in range(3) for j in range(3, 6)] + [(0, 1), (1, 2), (3, 4)]),
            "K5 (non-planar, 10 edges, 3n-6 = 9)": (5, list(itertools.combinations(range(5), 2))),
        }
        rej = 0
        for name, (n, E) in cases.items():
            try:
                tri_from_edges(n, E)
                print("    accepted (wrong): %s" % name)
            except NotATriangulation as e:
                print("    rejected: %s (%s)" % (name, e))
                rej += 1
        test("the input check rejects all %d damaged graphs" % len(cases), rej == len(cases))
        # damaged face lists
        badf = 0
        for faces in ([(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 2, 3)],          # inconsistent orientation
                      [(0, 1, 2), (0, 2, 3), (0, 3, 1)]):                   # a missing face
            try:
                Tri(4, faces)
            except NotATriangulation:
                badf += 1
        test("the face-list check rejects an inconsistently oriented K4 and a K4 with a face missing", badf == 2)
        # damaged drawings must be rejected by the verifier
        bad = list(B7_DRAWING_7x9); bad[1] = (2, 7)
        r1 = is_drawing(bad, B7_EDGES, 7, 9)[0]
        bad = list(B7_DRAWING_7x9); bad[1] = (4, 8)
        r2 = is_drawing(bad, B7_EDGES, 7, 9)[0]
        r3 = is_drawing(B7_DRAWING_7x9, B7_EDGES, 7, 8)[0]
        r4 = is_drawing(B7_DRAWING_7x9, B7_EDGES, 7, 9)[0]
        test("the verifier accepts the 7x9 drawing of B7 and rejects three damaged ones",
             r4 and not (r1 or r2 or r3))

    def t_generators():
        lv = gen_stacked(10)
        cnt = [len(lv[n]) for n in range(4, 11)]
        print("    stacked triangulations n=4..10: %s" % cnt)
        alln = {n: gen_all(n) for n in range(4, 11)}
        cnta = [len(alln[n]) for n in range(4, 11)]
        print("    all triangulations n=4..10: %s" % cnta)
        test("all triangulations n=4..10: 1,1,2,5,14,50,233 (OEIS A000109)",
             cnta == [1, 1, 2, 5, 14, 50, 233])
        same = all({c for (c, T, o) in alln[n] if is_stacked(T)} == {c for (c, T, o) in lv[n]}
                   for n in range(4, 11))
        test("stacking generator = stacked members of the flip generator for n=4..10 (%s)" % cnt, same)
        c7 = canon(B7)[0]
        test("B7 is one of the stacked triangulations with 7 vertices", c7 in {c for (c, _, _) in lv[7]})
        test("G8 and G9 are stacked", is_stacked(G8) and is_stacked(G9))
        # canonical form is invariant under relabelling and reflection
        import random
        rnd = random.Random(1)
        okc = True
        for (c, T, o) in alln[9][:20]:
            perm = list(range(9)); rnd.shuffle(perm)
            U = Tri(9, [tuple(perm[v] for v in f) for f in T.mirror().faces])
            okc &= canon(U)[0] == c
        test("canonical code invariant under random relabelling + reflection (20 graphs, n=9)", okc)
        state["all"] = alln

    def t_counts():
        for (name, T, W, H, exp) in [("octahedron", OCT, 6, 6, 0), ("octahedron", OCT, 6, 7, 192),
                                     ("B7", B7, 7, 8, 0), ("B7", B7, 8, 7, 0), ("B7", B7, 7, 9, 552)]:
            cnt, nodes, bad = count_drawings(T, W, H)
            print("    %s on %dx%d: %d labelled drawings (%d nodes, %d orientation-feasible non-drawings)"
                  % (name, W, H, cnt, nodes, bad))
            test("count mode: %s on %dx%d has %d labelled drawings (b7_check.py: %d)" % (name, W, H, cnt, exp),
                 cnt == exp and bad == 0)

    def t_decide():
        for (name, T, W, H, exp) in [("B7", B7, 7, 8, False), ("B7", B7, 8, 7, False), ("B7", B7, 7, 9, True),
                                     ("B7", B7, 8, 8, True),
                                     ("G8", G8, 8, 9, False), ("G8", G8, 9, 8, False), ("G8", G8, 8, 10, True),
                                     ("G9", G9, 9, 10, False), ("G9", G9, 10, 9, False), ("G9", G9, 9, 11, True)]:
            for sym in (True, False):
                c, o = canon(T)
                pts, nodes, bad = search(T, o, W, H, sym=sym)
                ok = (pts is not None) == exp and (pts is None or is_drawing(pts, T.edges(), W, H)[0])
                test("%s on %dx%d: %s (sym=%s, %d nodes)" % (name, W, H, "drawing" if pts else "none", sym, nodes), ok)

    def t_census():
        alln = state["all"]
        fails = {}
        for n in range(4, 11):
            g = Grid(n, n + 1)
            k = 0
            for (c, T, o) in alln[n]:
                pts, nodes, bad = search(T, o, n, n + 1, grid=g, sym=True)
                if bad or (pts is not None and not is_drawing(pts, T.edges(), n, n + 1)[0]):
                    raise RuntimeError("bad witness")
                if pts is None:
                    k += 1
                    if n <= 9:   # cross-check every failure without symmetry
                        p2, _, _ = search(T, o, n, n + 1, grid=g, sym=False)
                        if p2 is not None:
                            raise RuntimeError("sym and nosym disagree")
            fails[n] = k
            print("    n=%d: %d of %d triangulations without a drawing on %dx%d" % (n, k, len(alln[n]), n, n + 1),
                  flush=True)
        test("census n=4..10 on n x (n+1): failures 0,0,0,1,1,1,4",
             [fails[n] for n in range(4, 11)] == [0, 0, 0, 1, 1, 1, 4])

    state = {}
    print("validation")
    guarded("inputs", t_inputs)
    guarded("generators", t_generators)
    guarded("count mode", t_counts)
    guarded("decisions", t_decide)
    guarded("census", t_census)
    failed = [n for n, ok in results if not ok]
    print("RESULT: %s" % ("all %d tests passed" % len(results) if not failed
                          else "%d of %d tests FAILED: %s" % (len(failed), len(results), "; ".join(failed))))
    print("total time %.0f s" % (time.time() - t0))
    return 1 if failed else 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("validate")
    r = sub.add_parser("run")
    r.add_argument("--family", choices=["stacked", "all"], required=True)
    r.add_argument("--n", type=int, required=True)
    r.add_argument("--procs", type=int, default=4)
    r.add_argument("--out")
    r.add_argument("--limit", type=int, default=0)
    r.add_argument("--nosym", action="store_true")
    r.add_argument("--fresh", action="store_true", help="ignore an existing output file")
    r.add_argument("--max-seconds", type=float, default=3 * 3600)
    r.add_argument("--grids", help="comma-separated WxH list in search order (default: n x (n+1), "
                                   "n x (n+2), (n+1) x (n+1))")
    r.add_argument("--stop-at-drawing", action="store_true",
                   help="per graph, stop at the first grid with a drawing (the later grids stay undecided)")
    r.add_argument("--parents", nargs="*",
                   help="CSV files of the previous level; the outer faces of their witnesses are tried first")
    v = sub.add_parser("verify")
    v.add_argument("csv", nargs="+")
    s = sub.add_parser("summary")
    s.add_argument("csv")
    rc = sub.add_parser("recheck")
    rc.add_argument("csv", nargs="+")
    rc.add_argument("--grid", nargs="*")
    rc.add_argument("--procs", type=int, default=4)
    rc.add_argument("--faces-only", action="store_true",
                    help="propagate only the face constraints (the weaker propagation)")
    an = sub.add_parser("analyse")
    an.add_argument("csv", nargs="+")
    a = ap.parse_args(argv)
    if a.cmd == "analyse":
        return cmd_analyse(a)
    if a.cmd == "recheck":
        return cmd_recheck(a)
    if a.procs if a.cmd == "run" else False:
        if a.procs > 4:
            ap.error("at most 4 processes")
    if a.cmd == "validate":
        return cmd_validate(a)
    if a.cmd == "run":
        return cmd_run(a)
    if a.cmd == "verify":
        return cmd_verify(a)
    if a.cmd == "summary":
        summary(a.csv)
        return 0


if __name__ == "__main__":
    sys.exit(main())
