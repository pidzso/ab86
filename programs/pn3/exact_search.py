"""Exact search for nested sequences (P_n^3 with an end triangle as outer face).

A valid sequence: lattice points p_0..p_{n-1}, distinct x, distinct y,
p_j strictly inside triangle(p_{j-3}, p_{j-2}, p_{j-1}) for j >= 3,
first three non-collinear.  Every point lies in the first triangle, so the
bounding box is that of p_0 p_1 p_2.  Up to the symmetries of the box, one
vertex of the first triangle is the corner (0,0).

Usage: python exact_search.py NMAX [all]
Prints min (w+h) for n = 4..NMAX and one optimal sequence; with 'all' it
counts optimal sequences (with first-corner normalisation).
"""
import sys
from itertools import permutations

def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def strictly_inside(p, a, b, c):
    o = orient(a, b, c)
    if o == 0:
        return False
    s1 = orient(a, b, p); s2 = orient(b, c, p); s3 = orient(c, a, p)
    if o > 0:
        return s1 > 0 and s2 > 0 and s3 > 0
    return s1 < 0 and s2 < 0 and s3 < 0

def first_triangles(w, h):
    X, Y = w-1, h-1
    tris = []
    # case A: corner (0,0), right vertex (X, y), top vertex (x, Y)
    for y in range(1, Y):
        for x in range(1, X):
            tris.append(((0, 0), (X, y), (x, Y)))
    # case B: corners (0,0), (X,Y), middle vertex
    for x in range(1, X):
        for y in range(1, Y):
            tris.append(((0, 0), (X, Y), (x, y)))
    out = []
    for t in tris:
        if orient(*t) == 0:
            continue
        for perm in permutations(t):
            out.append(perm)
    return out

def search(n, w, h, minexc, find_all=False):
    """Return (count, example) of valid sequences of n points spanning w x h."""
    res = {'count': 0, 'ex': None, 'all': []}
    seq = []

    def dfs(a, b, c, cols, rows, k):
        # a,b,c = last three points (a oldest); k = points still to place
        if k == 0:
            res['count'] += 1
            if find_all:
                res['all'].append(list(seq))
            if res['ex'] is None:
                res['ex'] = list(seq)
            return not find_all
        xs = (a[0], b[0], c[0]); ys = (a[1], b[1], c[1])
        x0, x1 = min(xs), max(xs); y0, y1 = min(ys), max(ys)
        # subsequence a,b,c + k points: needs excess >= minexc[k+3]
        if (x1 - x0 + 1 - (k+3)) + (y1 - y0 + 1 - (k+3)) < minexc.get(k+3, 0):
            return False
        freec = [x for x in range(x0+1, x1) if not (cols >> x) & 1]
        freer = [y for y in range(y0+1, y1) if not (rows >> y) & 1]
        if len(freec) < k or len(freer) < k:
            return False
        for x in freec:
            for y in freer:
                p = (x, y)
                if strictly_inside(p, a, b, c):
                    seq.append(p)
                    if dfs(b, c, p, cols | (1 << x), rows | (1 << y), k-1):
                        return True
                    seq.pop()
        return False

    for t in first_triangles(w, h):
        seq[:] = list(t)
        cols = sum(1 << p[0] for p in t); rows = sum(1 << p[1] for p in t)
        if dfs(t[0], t[1], t[2], cols, rows, n-3):
            break
    search.last_all = res['all']
    return res['count'], res['ex']

def main():
    nmax = int(sys.argv[1])
    find_all = len(sys.argv) > 2 and sys.argv[2] == 'all'
    minexc = {3: 0}
    L = 6
    for n in range(4, nmax+1):
        # valid start: L(n) >= L(n-1) (delete the innermost point) and L(n) >= 2n
        L = max(L, 2*n)
        while True:
            found = None
            total = 0
            for w in range(n, L-n+1):
                h = L - w
                if h < w:
                    break   # w x h and h x w are mirror images (swap axes)
                cnt, ex = search(n, w, h, minexc, find_all)
                total += cnt
                if ex is not None and found is None:
                    found = (w, h, ex)
                if ex is not None and not find_all:
                    break
            if found:
                minexc[n] = L - 2*n
                print(f"n={n} min w+h={L} excess={L-2*n} grid={found[0]}x{found[1]} "
                      f"seq={found[2]}" + (f" count={total}" if find_all else ""), flush=True)
                break
            L += 1

if __name__ == '__main__':
    main()
