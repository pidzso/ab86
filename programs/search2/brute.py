"""Independent cross-check search: generic vertex-by-vertex placement with edge-crossing tests.

Uses no triangulation structure (no faces, no stacking tree, no convex-hull argument): each
vertex goes on any lattice point with a free row and a free column, and the partial drawing is
rejected as soon as two drawn edges touch outside a shared endpoint, two edges at a common
endpoint overlap, or a vertex lies on a drawn edge. Only symmetry used: x- and y-reflections of
the grid (first vertex in the lower-left quarter, inclusive of the middle line).
"""
from ndg import orient, on_segment, segments_touch, adjacent_edges_overlap


def brute(n, edges, W, H, limit=10 ** 9):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    order = [max(range(n), key=lambda v: len(adj[v]))]
    while len(order) < n:
        rest = [v for v in range(n) if v not in order]
        order.append(max(rest, key=lambda v: (len(adj[v] & set(order)), len(adj[v]))))
    idx = {v: i for i, v in enumerate(order)}
    back = [[u for u in adj[v] if idx[u] < idx[v]] for v in order]
    pos = [None] * n
    drawn = []  # list of (u, v) edges drawn
    usedx, usedy = set(), set()
    cnt = [0]

    def ok_new(v, q):
        for (a, b) in drawn:
            if on_segment(pos[a], pos[b], q):
                return False
        for u in back[idx[v]]:
            pu = pos[u]
            for z in range(n):
                if pos[z] is not None and z != u and on_segment(pu, q, pos[z]):
                    return False
            for (a, b) in drawn:
                if u == a or u == b:
                    other = b if u == a else a
                    if adjacent_edges_overlap(pu, q, pos[other]):
                        return False
                else:
                    if segments_touch(pu, q, pos[a], pos[b]):
                        return False
        # new edges among themselves share endpoint v
        bu = back[idx[v]]
        for i in range(len(bu)):
            for j in range(i + 1, len(bu)):
                if adjacent_edges_overlap(q, pos[bu[i]], pos[bu[j]]):
                    return False
        return True

    def rec(i):
        cnt[0] += 1
        if cnt[0] > limit:
            raise RuntimeError("budget")
        if i == n:
            return True
        v = order[i]
        xs = range((W - 1) // 2 + 1) if i == 0 else range(W)
        ys = range((H - 1) // 2 + 1) if i == 0 else range(H)
        for x in xs:
            if x in usedx:
                continue
            for y in ys:
                if y in usedy:
                    continue
                q = (x, y)
                if not ok_new(v, q):
                    continue
                pos[v] = q
                usedx.add(x)
                usedy.add(y)
                for u in back[i]:
                    drawn.append((u, v))
                if rec(i + 1):
                    return True
                for u in back[i]:
                    drawn.pop()
                usedx.discard(x)
                usedy.discard(y)
                pos[v] = None
        return False

    found = rec(0)
    return ("yes" if found else "no"), (list(pos) if found else None), cnt[0]
