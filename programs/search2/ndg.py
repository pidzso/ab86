"""Non-aligned grid drawings of stacked triangulations: exact search and an independent checker.

A non-aligned drawing on a W x H grid (W columns x = 0..W-1, H rows y = 0..H-1) puts the n vertices
on distinct columns and distinct rows, with a planar straight-line drawing.

Search strategy (face-rooted containment search, see README):
  * A planar straight-line drawing of a triangulation G realises its unique spherical embedding
    (up to mirror) with some face F as the outer triangle = convex hull. For a stacked triangulation
    and a fixed outer face F=abc there is a unique inner vertex v adjacent to a, b, c, and the
    remaining vertices split into the stacked triangulations inside abv, bcv, cav (the stacking tree
    rooted at F). The drawing is planar iff abc is non-degenerate and every vertex lies strictly
    inside the triangle of the face it is stacked into. No orientation is fixed, so both mirror
    images are covered; every face (one per automorphism orbit) is tried as outer face.
  * Search: place the outer triangle on a point triple (one per grid-symmetry orbit, all 6
    bijections), then repeatedly pick the pending face whose stacked vertex has the fewest
    candidate lattice points (strictly inside, on a free row and a free column) and branch on them.
  * Pruning (all sound): each pending face with k vertices to place needs >= k free columns and
    >= k free rows meeting its candidate set; the union over pending faces needs >= remaining
    vertices columns and rows (no more dead columns/rows than the slack W-n, H-n).
Every witness found is re-verified by verify_drawing, a generic edge-pair crossing checker that
does not use the stacking structure.
All arithmetic is on Python integers (exact).
"""
import itertools


class Budget(Exception):
    pass


# ---------------------------------------------------------------- generic exact geometry
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, c):
    """c lies on the closed segment ab (assumes nothing about collinearity)."""
    return (orient(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= c[1] <= max(a[1], b[1]))


def segments_touch(p1, p2, p3, p4):
    """Closed segments p1p2 and p3p4 share at least one point."""
    d1 = orient(p3, p4, p1)
    d2 = orient(p3, p4, p2)
    d3 = orient(p1, p2, p3)
    d4 = orient(p1, p2, p4)
    if ((d1 > 0 > d2) or (d1 < 0 < d2)) and ((d3 > 0 > d4) or (d3 < 0 < d4)):
        return True
    return (on_segment(p3, p4, p1) or on_segment(p3, p4, p2)
            or on_segment(p1, p2, p3) or on_segment(p1, p2, p4))


def adjacent_edges_overlap(u, a, b):
    """Segments ua and ub (sharing endpoint u) overlap beyond u."""
    if orient(u, a, b) != 0:
        return False
    return (a[0] - u[0]) * (b[0] - u[0]) + (a[1] - u[1]) * (b[1] - u[1]) > 0


def verify_drawing(n, edges, coords, W, H):
    """Return (True, '') if coords is a non-aligned planar straight-line drawing on W x H."""
    if len(coords) != n:
        return False, "wrong number of points"
    for (x, y) in coords:
        if not (0 <= x < W and 0 <= y < H):
            return False, "point outside grid"
    if len({x for x, _ in coords}) != n:
        return False, "two vertices share a column"
    if len({y for _, y in coords}) != n:
        return False, "two vertices share a row"
    for (u, v) in edges:
        for z in range(n):
            if z != u and z != v and on_segment(coords[u], coords[v], coords[z]):
                return False, "vertex %d on edge %d-%d" % (z, u, v)
    E = list(edges)
    for i in range(len(E)):
        a, b = E[i]
        for j in range(i + 1, len(E)):
            c, d = E[j]
            common = {a, b} & {c, d}
            if not common:
                if segments_touch(coords[a], coords[b], coords[c], coords[d]):
                    return False, "edges %d-%d and %d-%d cross" % (a, b, c, d)
            elif len(common) == 1:
                u = common.pop()
                x = a if b == u else b
                y = c if d == u else d
                if adjacent_edges_overlap(coords[u], coords[x], coords[y]):
                    return False, "edges %d-%d and %d-%d overlap" % (a, b, c, d)
    return True, ""


# ---------------------------------------------------------------- stacking tree
class Node:
    __slots__ = ("corners", "top", "size", "kids")


def decompose(adj, a, b, c, S):
    if not S:
        return None
    tops = [v for v in S if a in adj[v] and b in adj[v] and c in adj[v]]
    assert len(tops) == 1, "not a stacked triangulation w.r.t. this face"
    v = tops[0]
    rest = set(S) - {v}
    keys = [(a, b, v), (b, c, v), (c, a, v)]
    groups = {k: None for k in keys}
    seen = set()
    for s in rest:
        if s in seen:
            continue
        comp = {s}
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y in rest and y not in comp:
                    comp.add(y)
                    stack.append(y)
        seen |= comp
        nb = set()
        for x in comp:
            nb |= adj[x] & {a, b, c, v}
        k = [k for k in keys if set(k) == nb]
        assert len(k) == 1 and groups[k[0]] is None
        groups[k[0]] = comp
    nd = Node()
    nd.corners = (a, b, c)
    nd.top = v
    nd.size = len(S)
    nd.kids = [kid for kid in (decompose(adj, *k, groups[k] or set()) for k in keys) if kid]
    return nd


# ---------------------------------------------------------------- grid
class Grid:
    def __init__(self, W, H, n):
        self.W, self.H, self.n = W, H, n
        self.fullW = (1 << W) - 1
        self.colPts = [sum(1 << (y * W + x) for y in range(H)) for x in range(W)]
        self.rowPts = [self.fullW << (y * W) for y in range(H)]
        self.allPts = (1 << (W * H)) - 1
        self.cache = {}
        self.triples = self._root_filter(self._triples())

    def _root_filter(self, triples):
        """Drop triples whose interior cannot host the other n-3 vertices on distinct free
        columns and rows (same test as the search applies to the root face)."""
        W, k = self.W, self.n - 3
        out = []
        for t in triples:
            free = self.allPts
            for p in t:
                free &= ~(self.colPts[p % W] | self.rowPts[p // W])
            cand = self.interior(*t)[0] & free
            cp = rp = 0
            for y in range(self.H):
                ch = (cand >> (y * W)) & self.fullW
                if ch:
                    cp |= ch
                    rp |= 1 << y
            if cp.bit_count() >= k and rp.bit_count() >= k:
                out.append(t)
        return out

    def pt(self, p):
        return (p % self.W, p // self.W)

    def interior(self, p1, p2, p3):
        key = (p1, p2, p3) if p1 < p2 < p3 else tuple(sorted((p1, p2, p3)))
        r = self.cache.get(key)
        if r is not None:
            return r
        A, B, C = self.pt(p1), self.pt(p2), self.pt(p3)
        s = orient(A, B, C)
        m = 0
        ylo, yhi = self.H, -1
        cnt = 0
        if s != 0:
            sg = 1 if s > 0 else -1
            for y in range(min(A[1], B[1], C[1]) + 1, max(A[1], B[1], C[1])):
                for x in range(min(A[0], B[0], C[0]) + 1, max(A[0], B[0], C[0])):
                    P = (x, y)
                    if (sg * orient(A, B, P) > 0 and sg * orient(B, C, P) > 0
                            and sg * orient(C, A, P) > 0):
                        m |= 1 << (y * self.W + x)
                        ylo = min(ylo, y)
                        yhi = max(yhi, y)
                        cnt += 1
        cx3 = A[0] + B[0] + C[0]
        cy3 = A[1] + B[1] + C[1]
        r = (m, ylo, yhi, cx3, cy3)
        if len(self.cache) > 400000:
            self.cache.clear()
        self.cache[key] = r
        return r

    def symmetries(self):
        W, H = self.W, self.H
        maps = [lambda x, y: (x, y), lambda x, y: (W - 1 - x, y),
                lambda x, y: (x, H - 1 - y), lambda x, y: (W - 1 - x, H - 1 - y)]
        if W == H:
            maps += [lambda x, y: (y, x), lambda x, y: (H - 1 - y, x),
                     lambda x, y: (y, W - 1 - x), lambda x, y: (H - 1 - y, W - 1 - x)]
        return maps

    def _triples(self):
        """Point triples for the outer triangle, one per grid-symmetry orbit: distinct columns and
        rows, non-collinear, bounding box leaving at most W-n dead columns and H-n dead rows."""
        W, H, n = self.W, self.H, self.n
        sx, sy = W - n, H - n
        syms = self.symmetries()
        pts = [(x, y) for y in range(H) for x in range(W)]
        out = []
        for t in itertools.combinations(pts, 3):
            xs = [p[0] for p in t]
            ys = [p[1] for p in t]
            if len(set(xs)) < 3 or len(set(ys)) < 3:
                continue
            if min(xs) + (W - 1 - max(xs)) > sx or min(ys) + (H - 1 - max(ys)) > sy:
                continue
            if orient(*t) == 0:
                continue
            st = tuple(sorted(t))
            if any(tuple(sorted(f(*p) for p in t)) < st for f in syms):
                continue
            out.append(st)
        out.sort(key=lambda t: -abs(orient(*t)))
        return [tuple(p[1] * W + p[0] for p in t) for t in out]


# ---------------------------------------------------------------- containment search
class Searcher:
    def __init__(self, g, grid, limit):
        self.g = g
        self.grid = grid
        self.limit = limit
        self.nodes = 0
        n = g["n"]
        self.n = n
        self.adj = [set() for _ in range(n)]
        for a, b in g["edges"]:
            self.adj[a].add(b)
            self.adj[b].add(a)
        self.pos = [-1] * n

    def rec(self, pending, freePts, remaining):
        self.nodes += 1
        if self.nodes > self.limit:
            raise Budget()
        if not pending:
            return True
        G = self.grid
        W, fullW = G.W, G.fullW
        pos = self.pos
        best = None
        bestc = 0
        bestcnt = 1 << 30
        bestinfo = None
        ucols = 0
        urows = 0
        projs = []
        for nd in pending:
            a, b, c = nd.corners
            info = G.interior(pos[a], pos[b], pos[c])
            cand = info[0] & freePts
            if not cand:
                return False
            cp = 0
            rp = 0
            for y in range(info[1], info[2] + 1):
                ch = (cand >> (y * W)) & fullW
                if ch:
                    cp |= ch
                    rp |= 1 << y
            k = nd.size
            if cp.bit_count() < k or rp.bit_count() < k:
                return False
            projs.append((cp, rp, k))
            ucols |= cp
            urows |= rp
            cnt = cand.bit_count()
            if cnt < bestcnt or (cnt == bestcnt and k > best.size):
                best, bestc, bestcnt, bestinfo = nd, cand, cnt, info
        if ucols.bit_count() < remaining or urows.bit_count() < remaining:
            return False
        L = len(projs)
        if L > 2:
            for i in range(L):
                ci, ri, ki = projs[i]
                for j in range(i + 1, L):
                    cj, rj, kj = projs[j]
                    if (ci | cj).bit_count() < ki + kj or (ri | rj).bit_count() < ki + kj:
                        return False
        # candidates, nearest to the centroid first (ties: smaller point index y*W+x)
        cx3, cy3 = bestinfo[3], bestinfo[4]
        cl = []
        m = bestc
        while m:
            low = m & -m
            p = low.bit_length() - 1
            m ^= low
            x, y = p % W, p // W
            cl.append(((3 * x - cx3) ** 2 + (3 * y - cy3) ** 2, p, x, y))
        cl.sort()
        rest = [nd for nd in pending if nd is not best] + best.kids
        colPts, rowPts = G.colPts, G.rowPts
        for _, p, x, y in cl:
            pos[best.top] = p
            if self.rec(rest, freePts & ~(colPts[x] | rowPts[y]), remaining - 1):
                return True
        pos[best.top] = -1
        return False

    def run(self, faces=None):
        """Return ('yes', coords) / ('no', None); raises Budget past the node limit."""
        g, G, n = self.g, self.grid, self.n
        faces = faces if faces is not None else g["face_reps"]
        for f in faces:
            a, b, c = f
            root = decompose(self.adj, a, b, c, set(range(n)) - {a, b, c})
            pend0 = [root] if root else []
            for t in G.triples:
                for perm in itertools.permutations(t):
                    pos = self.pos
                    for i in range(n):
                        pos[i] = -1
                    free = G.allPts
                    for v, p in zip(f, perm):
                        pos[v] = p
                        x, y = p % G.W, p // G.W
                        free &= ~(G.colPts[x] | G.rowPts[y])
                    if self.rec(pend0, free, n - 3):
                        coords = [G.pt(p) for p in pos]
                        return "yes", coords
        return "no", None


_GRIDS = {}


def decide(g, W, H, limit):
    """Decide whether g has a non-aligned drawing on W x H. Returns (verdict, coords, nodes);
    verdict 'unknown' when the node limit is exceeded."""
    key = (W, H, g["n"])
    if key not in _GRIDS:
        _GRIDS[key] = Grid(W, H, g["n"])
    s = Searcher(g, _GRIDS[key], limit)
    try:
        verdict, coords = s.run()
    except Budget:
        return "unknown", None, s.nodes
    if verdict == "yes":
        ok, why = verify_drawing(g["n"], g["edges"], coords, W, H)
        assert ok, "search produced an invalid drawing: " + why
    return verdict, coords, s.nodes
