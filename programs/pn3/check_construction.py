"""Check the explicit construction attaining 2n + floor(n/3) - 1, and
validate exact_search.py against an unpruned brute force for small cases.

Construction, n = 3k + r, r in {0,1,2}, k >= 1, A = k + r, N = n - 1,
Y = 4k + r - 2:
  B_i = (i, i), R_i = (N - i, A + i), T_i = (A + i, Y - 2i)   (i = 0..k-1)
  order B_0 R_0 T_0 B_1 R_1 T_1 ... B_{k-1} R_{k-1} T_{k-1}, then B_k..B_{k+r-1}.
Grid n x (n + k - 1).
"""
import sys
from exact_search import strictly_inside, search

def construction(n):
    k, r = divmod(n, 3)
    A, N, Y = k + r, n - 1, 4*k + r - 2
    seq = []
    for i in range(k):
        seq += [(i, i), (N - i, A + i), (A + i, Y - 2*i)]
    for i in range(k, k + r):
        seq.append((i, i))
    return seq

def valid(seq):
    xs = [p[0] for p in seq]; ys = [p[1] for p in seq]
    if len(set(xs)) != len(seq) or len(set(ys)) != len(seq):
        return False
    from exact_search import orient
    if orient(*seq[:3]) == 0:
        return False
    return all(strictly_inside(seq[j], seq[j-3], seq[j-2], seq[j-1]) for j in range(3, len(seq)))

def lines(seq):
    xs = [p[0] for p in seq]; ys = [p[1] for p in seq]
    return (max(xs) - min(xs) + 1) + (max(ys) - min(ys) + 1)

def brute(n, w, h):
    """Unpruned, unsymmetrised count of valid sequences in w x h whose
    bounding box is the whole grid."""
    pts = [(x, y) for x in range(w) for y in range(h)]
    cnt = 0
    def ext(seq, cols, rows):
        nonlocal cnt
        if len(seq) == n:
            xs = [p[0] for p in seq]; ys = [p[1] for p in seq]
            if min(xs) == 0 and max(xs) == w-1 and min(ys) == 0 and max(ys) == h-1:
                cnt += 1
            return
        for p in pts:
            if p[0] in cols or p[1] in rows:
                continue
            if len(seq) >= 3 and not strictly_inside(p, seq[-3], seq[-2], seq[-1]):
                continue
            if len(seq) == 2:
                from exact_search import orient
                if orient(seq[0], seq[1], p) == 0:
                    continue
            ext(seq + [p], cols | {p[0]}, rows | {p[1]})
    ext([], set(), set())
    return cnt

if __name__ == '__main__':
    bad = [n for n in range(3, 401) if not (valid(construction(n)) and lines(construction(n)) == 2*n + n//3 - 1)]
    print("construction n=3..400: failures", bad)
    # brute-force validation of the pruned search (n = 6, 7)
    minexc = {3: 0, 4: 0, 5: 0, 6: 1}
    for (n, w, h) in [(6, 6, 6), (6, 6, 7), (7, 7, 7), (7, 7, 8)]:
        b = brute(n, w, h)
        c, ex = search(n, w, h, minexc, find_all=True)
        print(f"n={n} {w}x{h}: brute count={b} (all symmetries), pruned+normalised count={c}")
