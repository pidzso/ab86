# search1: gridsearch.py

Search program 1 of the paper (Section 4.2). Decides, for a triangulation and a grid, whether the triangulation has a planar straight-line non-aligned drawing on the grid. Written independently of `../search2`.

Requirements: Python 3 (tested with 3.14) with numpy (used only to precompute half-plane bit masks). All geometry is exact integer arithmetic. Run every command from this folder; `py` stands for the Python interpreter.

## Commands

    py gridsearch.py validate
    py gridsearch.py run --family all --n 11 --procs 4 --out results_all_n11.csv
    py gridsearch.py run --family all --n 12 --procs 4 --out results_all_n12.csv
    py gridsearch.py run --family stacked --n 13 --grids 13x14 --procs 4 --out results_stacked_n13_census.csv
    py gridsearch.py run --family stacked --n 13 --grids 14x14,13x15 --stop-at-drawing --procs 4 --out results_stacked_n13_2n2.csv
    py gridsearch.py verify results_all_n11.csv
    py gridsearch.py analyse results_all_n11.csv
    py gridsearch.py recheck results_all_n11.csv

- `validate` runs the validation tests below and exits with status 0 if and only if all pass (about one minute).
- `run` generates the family (`all` or `stacked`) with `n` vertices and decides every graph on the grids given by `--grids` (default n x (n+1), n x (n+2), (n+1) x (n+1), in this order; a drawing found on a grid is inherited by every later grid at least as large in both directions). `--stop-at-drawing` stops at the first grid with a drawing. `--parents CSV` only changes the order in which outer faces are tried. `run` resumes from an existing output file unless `--fresh` is given, and stops dispatching after `--max-seconds` (default 3 hours).
- `verify` re-checks every witness of a CSV against the definition and exits with status 0 if and only if all are drawings.
- `analyse` lists the graphs without a drawing, whether they are stacked, and which of B7 and the failures with 8 and 9 vertices they contain.
- `recheck` decides the graphs without a drawing again from their edge lists with every symmetry reduction switched off (`--faces-only` also replaces the propagation by the weaker one in which each face restricts only its third vertex).
- `--nosym` switches off every symmetry reduction in `run`.

Running times with 4 processes on a laptop: n = 11 all, about 13 min; n = 12 all, about 70 min (3 processes); n = 13 stacked, about 45 min (13 x 14) and 58 min (14 x 14). The recorded outputs are in `../data/search1_results.zip`.

## CSV format

One line per (graph, grid). Columns: `family`, `n`, `gid` (index in this program's order), `stacked` (1 if the graph is a stacked triangulation), `graph6`, `degseq` (descending, one hex digit per vertex), `edges` (`u-v` pairs in a canonical labelling, sorted), `grid` (`WxH`, W columns and H rows), `W`, `H`, `verdict` (`drawing` or `none`), `witness` (`x,y` of vertices 0, 1, ..., separated by `;`), `how` (`search`, or `inherited:WxH` for a drawing found on a contained grid, re-checked on this grid), `nodes`, `seconds`.

## Method

A triangulation with n >= 4 vertices has a unique rotation system up to reflection. A drawing has some face F as the outer face, drawn as a triangle with all other vertices strictly inside, and every inner face is a triangle whose orientation agrees with the rotation system. The search fixes one rotation system R (a drawing inducing the mirror of R becomes one inducing R under x -> W-1-x), tries every face as the outer face up to automorphisms of the graph, every placement of the outer face, and places the inner vertices one at a time (smallest domain first) with forward checking:

- a placed vertex removes its row and column from every unplaced vertex;
- for every directed edge (a, b), the set of vertices that must lie strictly to the left of the line ab is precomputed (if (a, b, c) is a 3-cycle whose left side does not contain F, then c and every vertex on that side lie strictly left of ab); when a and b are placed, each unplaced vertex of the set is restricted to that open half-plane and each placed one is tested;
- the unplaced vertices of such a set, and all unplaced vertices together, must still reach at least as many distinct free columns and rows as there are of them.

Outer-face placements are restricted to translates touching column 0 and row 0, to triangles whose interior contains n-3 cells with distinct free rows and columns, and to one placement per orbit of the rotations of the bounding box by 180 degrees (and 90 degrees on square grids). All of these are necessary conditions. A complete placement is accepted only after the full definition (`is_drawing`, the same code as `b7_check.py`) has been checked, so `drawing` always comes with a verified witness, and `none` means that the search space allowed by the necessary conditions is empty.

Generators: stacked triangulations by stacking a vertex into every face (up to automorphism) of the stacked triangulations with one vertex fewer; all triangulations by breadth-first search over edge flips (the flip graph is connected, Wagner 1936). Isomorphism classes by a canonical code (a breadth-first traversal of the rotation system from every directed edge of lexicographically largest degree pair, both orientations; the smallest code is used).

## Validation (`py gridsearch.py validate`)

- damaged inputs are rejected (B7 minus an edge, B7 with an edge moved or repeated, two non-planar graphs, an inconsistently oriented K4, a K4 with a face missing); the drawing checker rejects three damaged drawings of B7 and accepts the 7 x 9 drawing;
- generator counts: all triangulations with n = 4..10 vertices: 1, 1, 2, 5, 14, 50, 233; the stacked ones among them equal the output of the stacking generator (1, 1, 1, 3, 7, 24, 93); the canonical code is invariant under random relabelling and reflection;
- count mode (no symmetry, no translation normalisation, both orientations, every face, every leaf checked against the definition): 0 drawings of the octahedron on 6 x 6, 192 on 6 x 7, 0 of B7 on 7 x 8 and 8 x 7, 552 on 7 x 9, as in `b7_check.py`;
- decisions with and without symmetry reduction: B7 none on 7 x 8 and 8 x 7, drawing on 7 x 9 and 8 x 8; G8 (K4 stacked in all four faces) none on 8 x 9 and 9 x 8, drawing on 8 x 10; G9 (the 9-vertex failure) none on 9 x 10 and 10 x 9, drawing on 9 x 11;
- census: among all triangulations with n = 4..10 vertices, 0, 0, 0, 1, 1, 1, 4 have no drawing on the n x (n+1) grid; for n <= 9 each of them is decided again without symmetry reduction.

A successful run ends with `RESULT: all 34 tests passed`.
