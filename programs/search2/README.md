# search2: containment search for stacked triangulations

Search program 2 of the paper (Section 4.2). Decides, for a stacked triangulation and a grid, whether it has a planar straight-line non-aligned drawing on the grid. Written independently of `../search1` and of `b7_check.py`.

Requirements: Python 3 (tested with 3.14), standard library only; Go (tested with 1.27), standard library only. `py` stands for the Python interpreter; run every command from this folder (Git Bash or any shell).

## Files

- `gen.py`: all stacked triangulations with n vertices up to isomorphism, as rotation systems, with their faces and one face per automorphism orbit (`py gen.py NMAX OUTDIR` writes `OUTDIR/stacked_<n>.json` for 4 <= n <= NMAX).
- `ndg.py`: the exact checker `verify_drawing` (bounds, distinct columns and rows, no vertex on a non-incident edge, no two edges meeting outside a shared endpoint, no overlapping edges at a shared endpoint; exact integer orientation tests; no use of the triangulation structure) and the Python reference implementation `decide` of the search.
- `gosearch/main.go`: a port of the same search to Go with the same branching order, so that its node counts equal those of the Python reference; used for the production runs. The cache key of a triangle packs three point indices into 10-bit fields, so grids may have up to 1024 points.
- `brute.py`: an independent cross-check search without triangulation structure (places vertices one by one on free rows and columns and rejects a partial placement as soon as two edges touch or a vertex lies on an edge).
- `validate.py`: the validation suite (below).
- `postcheck.py`: re-verifies every witness of a result CSV with `verify_drawing`, checks that there is one row per graph and grid, counts verdicts, lists the graphs with no drawing on both 2n+2 grids, and with `--python-compare K` re-decides the first K graphs with the Python reference, requiring the same verdicts and node counts.

## Method

A drawing of a triangulation realises its embedding, unique up to mirror image, with some face F as the outer triangle. For a stacked triangulation and outer face F = abc there is exactly one inner vertex v adjacent to a, b and c, and the other vertices split into the stacked triangulations inside abv, bcv and cav (the stacking tree rooted at F). The drawing is planar if and only if abc is non-degenerate and every vertex lies strictly inside the triangle of the face into which it is stacked. No orientation is fixed, so mirror images are covered; every face is tried as the outer face, one per automorphism orbit (the `face_reps` of the input).

The search fixes the outer triangle first (all point triples with distinct rows and columns, one per orbit of the symmetry group of the grid, all six assignments of the face's vertices), then repeatedly takes the pending face whose stacked vertex has the fewest candidate points (strictly inside, on a free row and a free column) and branches on them, nearest to the centroid first. Pruning, all by necessary conditions: a pending face with k vertices still to place needs k free columns and k free rows that contain one of its candidate points; every pair of pending faces needs k1 + k2 of them in the union; all pending faces together need as many as vertices remain. Outer triangles whose bounding box would leave more empty columns or rows than the grid allows, or whose interior cannot host n - 3 vertices on distinct rows and columns, are dropped. All arithmetic is integer. A `yes` comes with a witness that `postcheck.py` re-verifies; `unknown` would mean that a node limit was hit (no limit was set).

## Commands

    py gen.py 13 graphs
    py validate.py graphs 7
    cd gosearch && go build -o ndgsearch.exe . && cd ..
    gosearch/ndgsearch.exe -graphs graphs/stacked_13.json -grids 13x14,13x15,14x14 -workers 4 -out stacked_13.csv
    py postcheck.py graphs/stacked_13.json stacked_13.csv --python-compare 30

The same for every n, with the grids n x (n+1), n x (n+2), (n+1) x (n+1) in this order (the order matters only for inheritance: a drawing found on n x (n+1) is reused on the larger grids). `-first I -count C` restricts a run to the graphs with index I to I+C-1; the n = 14 results were computed in chunks this way (`py gen.py 14 graphs` writes a 71 MB file; the whole n = 14 run takes about 4 hours with 3 to 4 workers). Recorded outputs: `../data/search2_results.zip` (n = 4..13) and `../data/search2_stacked14.zip` (n = 14, files `stacked_14_<first>.csv`). These runs used grids with at most 225 points.

CSV columns: `id` (`S<n>_<index>`, index in the order of `gen.py`), `n`, `edges` (sorted edge list, `u-v` separated by spaces), `grid` (`WxH`), `verdict` (`yes`/`no`/`unknown`), `method` (`search`, or `inherited:WxH`), `nodes`, `seconds`, `witness` (for `yes`: `x:y` of vertices 0, 1, ..., separated by spaces).

## Validation (`py validate.py graphs 7`, about 10 minutes)

B7 has no drawing on 7 x 8 and 8 x 7 and has one on 7 x 9 and 8 x 8; K4 stacked into all four faces has none on 8 x 9 and 9 x 8; all of these are confirmed by `brute.py`. Damaged drawings (crossing edges, shared row, shared column, vertex on an edge, point off the grid) are rejected. The containment search and `brute.py` agree on every stacked triangulation with at most 7 vertices on the grids n x n, n x (n+1), (n+1) x n, n x (n+2) and (n+1) x (n+1). A successful run ends with `ALL OK`.
