#!/usr/bin/env python3
"""b7_check.py -- self-contained checks for the paper on the graph B7.

Uses only the Python standard library and exact integer arithmetic.

  (a) verifies the drawing of B7 on 7 columns x 9 rows (Figure 2), and, as further
      test cases, drawings of G8 and G9, the triangulations with 8 and 9 vertices
      without a drawing on the n x (n+1) grid (Section 4.2), on the 8 x 10 and
      9 x 11 grids;
  (b) searches all placements of B7 on 7 columns x 8 rows (and 8 columns x 7 rows)
      using only the definition of a planar straight-line non-aligned drawing,
      with no assumption on the embedding and no symmetry reduction;
  (c) regenerates Table 1 and Table 2 of the paper and checks them against
      independent brute force.

Every final claim is an explicit test.  The script prints one line per test and a
final RESULT line, and exits with status 0 if all tests pass and 1 otherwise.  A
check that fails, including one that raises an exception, is reported as FAIL and
the run continues to the RESULT line.

In both modes the script tests that table1.tex and table2.tex in its folder, as
they are when the run starts, equal the regenerated tables.  A plain run writes no
file.  With --write it then writes the regenerated table1.tex and table2.tex and
b7_check_output.txt (a copy of the printed output) to the script's folder.

A drawing on a grid with W columns and H rows places vertex v at an integer point
(x_v, y_v) with 0 <= x_v < W and 0 <= y_v < H, all x_v distinct and all y_v
distinct.  Edges are closed straight segments.  The drawing is planar if two edges
meet only in a common endpoint and no vertex lies on an edge it does not belong to.
"""
import argparse
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))

B7_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
            (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6)]
B7_DRAWING_7x9 = [(0, 0), (2, 8), (6, 1), (1, 3), (3, 5), (4, 4), (5, 2)]

# G8: K4 on 1,2,3,5 with the vertices 0, 4, 6, 7 of degree 3 in its four faces
G8_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3),
            (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 7), (4, 5), (5, 6), (5, 7)]
G8_DRAWING_8x10 = [(0, 0), (2, 9), (7, 1), (1, 3), (3, 6), (4, 5), (5, 4), (6, 2)]
# G9: the 9-vertex triangulation without a 9 x 10 drawing
G9_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6),
            (2, 7), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (6, 7), (6, 8)]
G9_DRAWING_9x11 = [(8, 0), (0, 1), (6, 10), (7, 4), (1, 2), (3, 5), (4, 6), (5, 7), (2, 3)]

OCTAHEDRON_EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3),
                    (2, 5), (3, 4), (3, 5), (4, 5)]


# ----------------------------------------------------------------- geometry
def orient(a, b, c):
    """Twice the signed area of triangle abc (positive: counterclockwise)."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    """p lies on the closed segment ab."""
    return (orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def sgn(v):
    return (v > 0) - (v < 0)


def segments_meet(a, b, c, d):
    """The closed segments ab and cd have a common point."""
    o1, o2 = sgn(orient(a, b, c)), sgn(orient(a, b, d))
    o3, o4 = sgn(orient(c, d, a)), sgn(orient(c, d, b))
    if o1 == 0 and o2 == 0:
        return on_segment(a, b, c) or on_segment(a, b, d) or on_segment(c, d, a) or on_segment(c, d, b)
    return o1 * o2 <= 0 and o3 * o4 <= 0


def strictly_inside(p, a, b, c):
    """p lies in the open triangle abc (abc not degenerate)."""
    s1, s2, s3 = sgn(orient(a, b, p)), sgn(orient(b, c, p)), sgn(orient(c, a, p))
    return s1 != 0 and s1 == s2 == s3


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
                return False, "vertex %d lies on edge %d%d" % (w, u, v)
    for (e, f) in itertools.combinations(edges, 2):
        if set(e) & set(f):
            continue   # adjacent edges: an overlap would put a vertex on an edge (checked above)
        if segments_meet(pts[e[0]], pts[e[1]], pts[f[0]], pts[f[1]]):
            return False, "edges %d%d and %d%d meet" % (e + f)
    return True, "valid"


# ------------------------------------------------------- exhaustive search
class Search:
    """Backtracking over all placements, checking only the definition.

    Vertices are placed one at a time in a fixed order.  A partial placement is
    rejected exactly when two placed vertices share a row or column, a placed vertex
    lies on an edge between placed vertices, or two edges between placed vertices
    without a common endpoint meet.  Every drawing extends a partial placement that
    is never rejected, so the search is complete.
    """

    def __init__(self, W, H):
        self.W, self.H = W, H
        P = [(x, y) for x in range(W) for y in range(H)]
        self.P = P
        segs, sid = [], {}
        for i in range(len(P)):
            for j in range(i + 1, len(P)):
                if P[i][0] != P[j][0] and P[i][1] != P[j][1]:
                    sid[i, j] = sid[j, i] = len(segs)
                    segs.append((i, j))
        conf = [0] * len(segs)          # segments without common endpoint that meet s
        for s, (i, j) in enumerate(segs):
            for t in range(s + 1, len(segs)):
                k, l = segs[t]
                if k in (i, j) or l in (i, j):
                    continue
                if segments_meet(P[i], P[j], P[k], P[l]):
                    conf[s] |= 1 << t
                    conf[t] |= 1 << s
        pts_on = [0] * len(segs)        # grid points other than the endpoints on s
        through = [0] * len(P)          # segments through point p (p not an endpoint)
        for s, (i, j) in enumerate(segs):
            for p in range(len(P)):
                if p not in (i, j) and on_segment(P[i], P[j], P[p]):
                    pts_on[s] |= 1 << p
                    through[p] |= 1 << s
        self.sid, self.conf, self.pts_on, self.through = sid, conf, pts_on, through

    def run(self, edges, order):
        n = len(order)
        pos = {v: k for k, v in enumerate(order)}
        back = [[] for _ in range(n)]
        for (u, v) in edges:
            a, b = sorted((pos[u], pos[v]))
            back[b].append(a)
        W, H, sid, conf, pts_on, through = self.W, self.H, self.sid, self.conf, self.pts_on, self.through
        idx = [0] * n
        stats = {"count": 0, "nodes": 0, "first": None}

        def rec(k, usedx, usedy, segmask, ptmask):
            if k == n:
                stats["count"] += 1
                if stats["first"] is None:
                    pl = [None] * n
                    for kk, v in enumerate(order):
                        pl[v] = self.P[idx[kk]]
                    stats["first"] = pl
                return
            for x in range(W):
                if usedx >> x & 1:
                    continue
                for y in range(H):
                    if usedy >> y & 1:
                        continue
                    stats["nodes"] += 1
                    p = x * H + y
                    if through[p] & segmask:
                        continue
                    new = 0
                    ok = True
                    for a in back[k]:
                        s = sid[p, idx[a]]
                        if conf[s] & segmask or pts_on[s] & ptmask:
                            ok = False
                            break
                        new |= 1 << s
                    if not ok:
                        continue
                    idx[k] = p
                    rec(k + 1, usedx | 1 << x, usedy | 1 << y, segmask | new, ptmask | 1 << p)

        rec(0, 0, 0, 0, 0)
        return stats


# --------------------------------------------------------------- Table 1
def outer_triangles(h):
    """Spanning triangles of the 7 x h box with a corner at (0,0), up to the
    reflections x -> 6-x, y -> h-1-y.  Type I: corners (0,0), (a,b), (6,h-1); the
    half-turn swaps (a,b) with (6-a,h-1-b) and only the lexicographically smaller
    of the two is listed.  Type II: corners (0,0), (a,h-1), (6,b)."""
    top, out = h - 1, []
    for a in range(1, 6):
        for b in range(1, top):
            if orient((0, 0), (a, b), (6, top)) != 0 and (a, b) < (6 - a, top - b):
                out.append(((0, 0), (a, b), (6, top)))
    for a in range(1, 6):
        for b in range(1, top):
            out.append(((0, 0), (a, top), (6, b)))
    out.sort(key=lambda t: (t[1], t[2]))
    return out


def candidates(tri, h):
    cols = {c[0] for c in tri}
    rows = {c[1] for c in tri}
    cand = {}
    for x in range(7):
        if x in cols:
            continue
        cand[x] = [y for y in range(h) if y not in rows and strictly_inside((x, y), *tri)]
    return cand


def hall_witness(cand):
    """Smallest set K of columns whose candidates use fewer than |K| rows."""
    cols = sorted(cand)
    for r in range(1, len(cols) + 1):
        for K in itertools.combinations(cols, r):
            R = sorted(set().union(*[set(cand[x]) for x in K]))
            if len(R) < len(K):
                return K, R
    return None


def inner_sets(cand):
    cols = sorted(cand)
    out = []
    for choice in itertools.product(*[cand[x] for x in cols]):
        if len(set(choice)) == len(choice):
            out.append(tuple(zip(cols, choice)))
    return out


def fmt_pt(p):
    return "(%d,%d)" % p


def table1():
    rows, survivors = [], []
    for h in (7, 8):
        for tri in outer_triangles(h):
            cand = candidates(tri, h)
            wit = hall_witness(cand)
            sets = inner_sets(cand)
            # the consistency of witnesses and inner sets is tested in main()
            if wit is None and sets:
                survivors.append((h, tri, [p for p in sets[0]]))
            rows.append((h, tri, cand, wit, sets))
    return rows, survivors


TABLE1_HEAD = r"$T_j$ & $h$ & $c_2$ & $c_3$ & candidate rows $Y(x)$ & witness or inner points\\ \hline"


def table1_text(rows, survivors):
    """Text output and LaTeX for Table 1.  The triangles are numbered T_1, ..., T_80.
    Triangles whose witness is a single empty column go into a run-in list; the
    other triangles are printed in full."""
    lines, full, short = [], [], {7: [], 8: []}
    sid = {(h, tri): k for k, (h, tri, _) in enumerate(survivors)}
    count = {7: 0, 8: 0}
    for num, (h, tri, cand, wit, sets) in enumerate(rows, start=1):
        count[h] += 1
        cstr = "; ".join("%d: %s" % (x, ",".join(map(str, cand[x])) if cand[x] else "--") for x in sorted(cand))
        if wit:
            K, R = wit
            w = "cols %s: rows %s" % (",".join(map(str, K)), ",".join(map(str, R)) if R else "none")
            wt = "$K=\\{%s\\}$, $R=%s$" % (",".join(map(str, K)), "\\{" + ",".join(map(str, R)) + "\\}" if R else "\\emptyset")
        else:
            k = sid[(h, tri)]
            w = "S%d inner %s" % (k, " ".join(fmt_pt(p) for p in sets[0]))
            wt = "$S_{%d}$: %s" % (k, " ".join(fmt_pt(p) for p in sets[0]))
        lines.append("%2d h=%d  %s %s  cand {%s}  %s" % (num, h, fmt_pt(tri[1]), fmt_pt(tri[2]), cstr, w))
        if wit and len(wit[0]) == 1 and not wit[1]:
            short[h].append("$T_{%d}$:~%s~%s~$x{=}%d$" % (num, fmt_pt(tri[1]), fmt_pt(tri[2]), wit[0][0]))
        else:
            full.append("$T_{%d}$ & %d & %s & %s & %s & %s \\\\" % (num, h, fmt_pt(tri[1]), fmt_pt(tri[2]), cstr, wt))
    nshort = len(short[7]) + len(short[8])
    tex = [r"\begin{longtable}{@{}lrllll@{}}",
           r"\caption{The $%d$ outer triangles $T_1,\dots,T_{%d}$. The $%d$ triangles whose witness is a single "
           r"empty column are listed after the table; the other $%d$ are listed in full.}\label{tab:one}\\"
           % (len(rows), len(rows), nshort, len(full)),
           TABLE1_HEAD, r"\endfirsthead", TABLE1_HEAD, r"\endhead"]
    tex += full
    tex.append(r"\end{longtable}")
    for h in (7, 8):
        tex.append(r"{\raggedright\noindent\emph{Triangles with $h=%d$ and an empty column $x$:} %s.\par}"
                   % (h, "; ".join(short[h])))
    return lines, tex, count, nshort


def survivors_by_brute_force():
    """All 7-point sets in the 7 x 8 grid with distinct rows and columns whose
    convex hull is a triangle with the other 4 points strictly inside, reduced by
    translation and the two reflections to the form used in Table 1."""
    found = set()
    for ys in itertools.permutations(range(8), 7):
        pts = list(zip(range(7), ys))
        lo, hi = min(ys), max(ys)
        h = hi - lo + 1
        pts = [(x, y - lo) for (x, y) in pts]
        for tri in itertools.combinations(pts, 3):
            if orient(*tri) == 0:
                continue
            rest = [p for p in pts if p not in tri]
            if all(strictly_inside(p, *tri) for p in rest):
                images = []
                for fx in (False, True):
                    for fy in (False, True):
                        im = sorted(((6 - x) if fx else x, (h - 1 - y) if fy else y) for (x, y) in pts)
                        images.append((h, tuple(im)))
                found.add(min(images))
    return found


def survivor_key(h, tri, inner):
    pts = sorted(list(tri) + list(inner))
    images = []
    for fx in (False, True):
        for fy in (False, True):
            im = sorted(((6 - x) if fx else x, (h - 1 - y) if fy else y) for (x, y) in pts)
            images.append((h, tuple(im)))
    return min(images)


# --------------------------------------------------------------- Table 2
STACKED = {0, 5, 6}
ROTATION_AT_2 = [1, 0, 3, 6, 4, 5]


def ccw_order(p, others, start_dir):
    """Sort points counterclockwise around p, starting from direction start_dir."""
    def key_less(a, b):
        # compare angles of a-p and b-p measured counterclockwise from start_dir, exact
        def half(q):
            v = (q[0] - p[0], q[1] - p[1])
            c = start_dir[0] * v[1] - start_dir[1] * v[0]
            d = start_dir[0] * v[0] + start_dir[1] * v[1]
            return 0 if (c > 0 or (c == 0 and d > 0)) else 1
        ha, hb = half(a), half(b)
        if ha != hb:
            return ha < hb
        return orient(p, a, b) > 0
    import functools
    return sorted(others, key=functools.cmp_to_key(lambda a, b: -1 if key_less(a, b) else (1 if key_less(b, a) else 0)))


def blocked(p, pts):
    for r in pts:
        if r == p:
            continue
        for q in pts:
            if q not in (p, r) and on_segment(p, r, q):
                return q, r
    return None


def link_order(p, pts, corners):
    others = [q for q in pts if q != p]
    if p in corners:
        c1, c2 = [c for c in corners if c != p]
        if orient(p, c1, c2) < 0:
            c1, c2 = c2, c1
        order = ccw_order(p, others, (c1[0] - p[0], c1[1] - p[1]))
        assert order[0] == c1 and order[-1] == c2
        return order
    return ccw_order(p, others, (1, 0))


def check_b(p, order, parity, corners, inner_pts):
    """Condition (b) of the paper. parity 1: stacked vertices at positions 1,3,5 of
    the order; parity 2: at positions 2,4,6.  Returns None if satisfied, else the
    sub-condition violated and the points involved."""
    m = len(order)
    stacked = [i for i in range(m) if i % 2 == (0 if parity == 1 else 1)]
    for i in stacked:
        s = order[i]
        if p in corners and i in (0, m - 1):
            # (b3): s is the stacked one of the other two corners
            l2 = order[1] if i == 0 else order[m - 2]
            l6 = order[m - 1] if i == 0 else order[0]
            for q in inner_pts:
                if q != l2 and not strictly_inside(q, p, l2, l6):
                    return ("b3", "%s not in %s%s%s" % (fmt_pt(q), fmt_pt(p), fmt_pt(l2), fmt_pt(l6)))
            continue
        x, y = order[(i - 1) % m], order[(i + 1) % m]
        if s in corners:
            # (b2): p is inner and s is a corner
            if {x, y} != set(corners) - {s}:
                return ("b2", "corner %s between %s,%s" % (fmt_pt(s), fmt_pt(x), fmt_pt(y)))
            continue
        # (b1): s is not a corner
        if not strictly_inside(s, p, x, y):
            return ("b1", "%s not in %s%s%s" % (fmt_pt(s), fmt_pt(p), fmt_pt(x), fmt_pt(y)))
    return None


def analyse_point(p, pts, corners):
    """Apply (a) and (b) with vertex 2 at p. Returns the list of (condition, text),
    whether some parity survives, and the angular order."""
    bl = blocked(p, pts)
    if bl:
        q, r = bl
        return [("a", "%s on %s%s" % (fmt_pt(q), fmt_pt(p), fmt_pt(r)))], False, None
    inner_pts = [q for q in pts if q not in corners]
    order = link_order(p, pts, corners)
    res, survive = [], False
    for parity in (1, 2):
        rb = check_b(p, order, parity, corners, inner_pts)
        if rb:
            res.append(rb)
        else:
            res.append(("ok", "passes"))
            survive = True
    return res, survive, order


def realised_by_b7(pts_by_vertex):
    """Control: in an actual drawing the point of vertex 2 must pass (a) and (b)."""
    pts = list(pts_by_vertex)
    # outer corners: the points not strictly inside the convex hull triangle
    corners = None
    for tri in itertools.combinations(pts, 3):
        if orient(*tri) != 0 and all(strictly_inside(q, *tri) for q in pts if q not in tri):
            corners = tri
    if corners is None:
        return False, None, [("hull", "the convex hull is not a triangle with the other points inside")]
    res, survive, order = analyse_point(pts_by_vertex[2], pts, corners)
    return survive, order, res


def tex_reason(code, text):
    """LaTeX form of a reason: 'q on ab' -> q in ab, 'q not in abc' -> q notin abc."""
    t = text.replace(" not in ", r" $\notin$ ").replace(" on ", r" $\in$ ").replace(")(", r")\,(")
    return "(%s) %s" % (code, t)


def table2(survivors):
    lines, tex, all_excluded = [], [], True
    for k, (h, tri, inner) in enumerate(survivors):
        pts = list(tri) + list(inner)
        lines.append("S%d (h=%d): corners %s; inner %s" % (k, h, " ".join(map(fmt_pt, tri)), " ".join(map(fmt_pt, inner))))
        if k:
            tex.append(r"\hline\noalign{\smallskip}")
        tex.append(r"\multicolumn{4}{@{}l}{$\boldsymbol{S_{%d}}$ ($h=%d$): corners %s;\quad inner points %s} \\" % (
            k, h, " ".join(map(fmt_pt, tri)), " ".join(map(fmt_pt, inner))))
        blocked_tex, rows_tex = [], []
        for p in sorted(pts):
            res, survive, order = analyse_point(p, pts, tri)
            if survive:
                all_excluded = False
            star = "$^*$" if p in tri else ""
            if res[0][0] == "a":
                lines.append("   p=%s%s: (a) %s" % (fmt_pt(p), " (corner)" if p in tri else "", res[0][1]))
                blocked_tex.append("%s%s: %s" % (fmt_pt(p), star, res[0][1].replace(" on ", r" $\in$ ").replace(")(", r")\,(")))
            else:
                lines.append("   p=%s%s: order %s | parity 1: (%s) %s | parity 2: (%s) %s" % (
                    fmt_pt(p), " (corner)" if p in tri else "", " ".join(map(fmt_pt, order)),
                    res[0][0], res[0][1], res[1][0], res[1][1]))
                rows_tex.append(r"%s%s & %s & %s & %s \\" % (
                    fmt_pt(p), star, " ".join(map(fmt_pt, order)), tex_reason(*res[0]), tex_reason(*res[1])))
        tex.append(r"\multicolumn{4}{@{}p{\tabletwowidth}@{}}{\raggedright\hangindent=1em (a)\enspace %s} \\" % r";\quad ".join(blocked_tex))
        tex.extend(rows_tex)
        tex.append(r"\noalign{\smallskip}")
    return lines, tex, all_excluded


# ------------------------------------------------------------------- main
def main(argv=None):
    ap = argparse.ArgumentParser(description="Checks for the paper on the graph B7.")
    ap.add_argument("--write", action="store_true",
                    help="after the checks, write table1.tex, table2.tex and b7_check_output.txt; "
                         "without it no file is written")
    args = ap.parse_args(argv)
    out, results = [], []
    state = {}

    def say(s=""):
        print(s)
        out.append(s)
        sys.stdout.flush()

    def test(name, cond):
        results.append((name, bool(cond)))
        say("  [%s] %s" % ("PASS" if cond else "FAIL", name))

    def guarded(name, fn):
        """Run one group of checks; an exception counts as a failed test and the run goes on."""
        try:
            fn()
        except Exception as e:
            test("%s (raised %s: %s)" % (name, type(e).__name__, e), False)

    t0 = time.time()
    say("b7_check.py")
    say("B7 edges: " + " ".join("%d%d" % e for e in B7_EDGES))

    # the table files in this folder, read before anything can be written
    committed = {}
    for name in ("table1.tex", "table2.tex"):
        path = os.path.join(HERE, name)
        committed[name] = None
        if os.path.exists(path):
            with open(path, encoding="ascii", errors="replace", newline="") as f:
                committed[name] = f.read()

    # ---- (a) drawings
    def check_drawings():
        ok, why = is_drawing(B7_DRAWING_7x9, B7_EDGES, 7, 9)
        say("  B7 on 7x9 %s: %s" % (" ".join(map(fmt_pt, B7_DRAWING_7x9)), why))
        test("B7 drawing on 7x9 is valid", ok)
        ok8, why8 = is_drawing(G8_DRAWING_8x10, G8_EDGES, 8, 10)
        say("  G8 on 8x10 %s: %s" % (" ".join(map(fmt_pt, G8_DRAWING_8x10)), why8))
        test("G8 drawing on 8x10 is valid", ok8)
        ok9, why9 = is_drawing(G9_DRAWING_9x11, G9_EDGES, 9, 11)
        say("  G9 on 9x11 %s: %s" % (" ".join(map(fmt_pt, G9_DRAWING_9x11)), why9))
        test("G9 drawing on 9x11 is valid", ok9)

    def check_structure():
        def adj(edges, n):
            A = [set() for _ in range(n)]
            for u, v in edges:
                A[u].add(v); A[v].add(u)
            return A

        def is_k4_all_faces_stacked(edges, verts):
            A = adj(edges, 10)
            A = [A[v] & set(verts) for v in range(10)]
            low = [v for v in verts if len(A[v]) == 3]
            core = [v for v in verts if v not in low]
            return (len(low) == 4 and len(core) == 4 and all(A[v] <= set(core) for v in low)
                    and all(set(core) - {v} <= A[v] for v in core)
                    and len({frozenset(A[v]) for v in low}) == 4)

        A7 = adj(B7_EDGES, 7)
        say("  B7: %d edges = 3n-6; vertex 2 adjacent to all others: %s; degrees %s"
            % (len(B7_EDGES), A7[2] == set(range(7)) - {2}, [len(a) for a in A7]))
        say("  G8 is K4 with a degree-3 vertex in each face: %s"
            % is_k4_all_faces_stacked(G8_EDGES, list(range(8))))
        A9 = adj(G9_EDGES, 9)
        hits = [v for v in range(9) if len(A9[v]) == 3
                and is_k4_all_faces_stacked([e for e in G9_EDGES if v not in e], [u for u in range(9) if u != v])]
        say("  G9 has %d edges = 3n-6, and removing its degree-3 vertex %s leaves a copy of G8"
            % (len(G9_EDGES), hits))
        test("B7 has 15 = 3n-6 edges and vertex 2 is adjacent to all other vertices",
             len(B7_EDGES) == 15 and A7[2] == set(range(7)) - {2})
        test("G8 is K4 with a vertex of degree 3 in each of its four faces",
             is_k4_all_faces_stacked(G8_EDGES, list(range(8))))
        test("G9 has 21 = 3n-6 edges and removing vertex 0 leaves a copy of G8",
             len(G9_EDGES) == 21 and hits == [0])

    def check_controls():
        # the checker must reject faulty drawings
        bad = list(B7_DRAWING_7x9); bad[1] = (2, 7)
        r1 = is_drawing(bad, B7_EDGES, 7, 9)
        say("  control, B7 with vertex 1 moved to (2,7): %s" % r1[1])
        bad = list(B7_DRAWING_7x9); bad[1] = (4, 8)
        r2 = is_drawing(bad, B7_EDGES, 7, 9)
        say("  control, B7 with vertex 1 moved to (4,8): %s" % r2[1])
        r3 = is_drawing(B7_DRAWING_7x9, B7_EDGES, 7, 8)
        say("  control, B7 drawing on 7x8: %s" % r3[1])
        test("the verifier rejects the three faulty drawings", not (r1[0] or r2[0] or r3[0]))

    say()
    say("(a) verification of drawings from the definition")
    guarded("verification of the drawings", check_drawings)
    guarded("structure of the examples", check_structure)
    guarded("controls of the verifier", check_controls)

    # ---- (b) exhaustive search
    say()
    say("(b) exhaustive search from the definition (no embedding, no symmetry)")
    order = [2, 1, 3, 4, 0, 5, 6]
    for (name, edges, W, H, ordr, expected) in [
            ("octahedron (control)", OCTAHEDRON_EDGES, 6, 6, [0, 1, 2, 3, 4, 5], 0),
            ("octahedron (control)", OCTAHEDRON_EDGES, 6, 7, [0, 1, 2, 3, 4, 5], 192),
            ("B7", B7_EDGES, 7, 8, order, 0),
            ("B7", B7_EDGES, 8, 7, order, 0),
            ("B7", B7_EDGES, 7, 9, order, 552)]:
        def check_search(name=name, edges=edges, W=W, H=H, ordr=ordr, expected=expected):
            t = time.time()
            st = Search(W, H).run(edges, ordr)
            say("  %s on %d columns x %d rows: %d drawings (%d placements tried, %.0f s)%s" % (
                name, W, H, st["count"], st["nodes"], time.time() - t,
                "; first: " + " ".join(map(fmt_pt, st["first"])) if st["first"] else ""))
            test("%s on %d x %d: %d drawings found, %d expected" % (name, W, H, st["count"], expected),
                 st["count"] == expected and (st["first"] is None or is_drawing(st["first"], edges, W, H)[0]))
        guarded("search for %s on %d x %d" % (name, W, H), check_search)

    # ---- (c) tables
    def check_table1():
        rows, survivors = table1()
        lines, tex1, count, nshort = table1_text(rows, survivors)
        state["survivors"], state["tex1"] = survivors, tex1
        for l in lines:
            say("  " + l)
        nwit = sum(1 for r in rows if r[3])
        say("  triangles: %d for h=7, %d for h=8, total %d; excluded by a witness: %d (a single empty column: %d); "
            "survivors: %d" % (count[7], count[8], len(rows), nwit, nshort, len(survivors)))
        test("Table 1 has 35 triangles with h=7 and 45 with h=8",
             count[7] == 35 and count[8] == 45 and len(rows) == 80)
        test("69 triangles have a witness, 57 of them a single empty column",
             nwit == 69 and nshort == 57)
        test("11 triangles have no witness, each with exactly one choice of inner points, and the others have none",
             len(survivors) == 11 and all(len(r[4]) == 1 for r in rows if not r[3])
             and all(not r[4] for r in rows if r[3]))

    def check_survivors():
        survivors = state["survivors"]
        bf = survivors_by_brute_force()
        keys = {survivor_key(h, tri, inner) for (h, tri, inner) in survivors}
        say("  cross-check over all %d point sets of 7 x 8 with distinct rows and columns: %d classes with a triangular hull "
            "and 4 points inside" % (40320, len(bf)))
        test("these classes are exactly the 11 point sets of Table 1", bf == keys)

    def check_table2():
        lines2, tex2, all_excluded = table2(state["survivors"])
        state["tex2"] = tex2
        for l in lines2:
            say("  " + l)
        test("every position of vertex 2 in every set fails (a) or (b)", all_excluded)

    def check_labellings():
        # brute force on the surviving point sets
        nd = 0
        for (h, tri, inner) in state["survivors"]:
            pts = list(tri) + list(inner)
            for perm in itertools.permutations(pts):
                if is_drawing(list(perm), B7_EDGES, 7, h)[0]:
                    nd += 1
        say("  brute force: all 11 x 5040 labellings of the surviving sets checked against the definition: %d drawings" % nd)
        test("no labelling of the 11 point sets is a drawing of B7", nd == 0)

    def check_control_b7():
        surv, order9, res9 = realised_by_b7(B7_DRAWING_7x9)
        say("  control: in the 7x9 drawing, vertex 2 at %s has order %s; results %s"
            % (fmt_pt(B7_DRAWING_7x9[2]), " ".join(map(fmt_pt, order9 or [])), [r[0] for r in res9]))
        test("control: vertex 2 of the 7x9 drawing passes (a) and (b)", surv)

    say()
    say("(c) Table 1: spanning triangles of the 7 x h box, corner (0,0), up to reflection")
    guarded("Table 1", check_table1)
    guarded("cross-check of the 11 point sets", check_survivors)
    say()
    say("(c) Table 2: vertex 2 at each point of each surviving set")
    guarded("Table 2", check_table2)
    guarded("labellings of the 11 point sets", check_labellings)
    guarded("control for conditions (a) and (b)", check_control_b7)

    # ---- the table files in this folder
    texts = {}
    if "tex1" in state:
        texts["table1.tex"] = "% generated by b7_check.py\n" + "\n".join(state["tex1"]) + "\n"
    if "tex2" in state:
        texts["table2.tex"] = "% generated by b7_check.py\n" + "\n".join(state["tex2"]) + "\n"
    say()
    for name in ("table1.tex", "table2.tex"):
        if name not in texts:
            test("%s on disk equals the regenerated table (the table was not regenerated)" % name, False)
        elif committed[name] is None:
            test("%s on disk equals the regenerated table (no such file)" % name, False)
        else:
            test("%s on disk equals the regenerated table" % name, committed[name] == texts[name])
    if args.write:
        def write_tables():
            for name, text in texts.items():
                with open(os.path.join(HERE, name), "w", encoding="ascii", newline="\n") as f:
                    f.write(text)
            say("wrote %s" % " and ".join(sorted(texts)) if texts else "no table was written")
        guarded("writing the tables", write_tables)

    failed = [n for n, ok in results if not ok]
    say()
    if failed:
        say("RESULT: %d of %d tests FAILED: %s" % (len(failed), len(results), "; ".join(failed)))
    else:
        say("RESULT: all %d tests passed" % len(results))
    say("total time %.0f s" % (time.time() - t0))
    if args.write:
        with open(os.path.join(HERE, "b7_check_output.txt"), "w", encoding="ascii", errors="replace", newline="\n") as f:
            f.write("\n".join(out) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
