# Lean 4 formalization for "A Planar Graph That Needs 2n+2 Grid Lines in a Non-Aligned Drawing"

Three Lean files check Theorem 1, Lemma 5 and Theorem 2 of the paper, the lower bounds of Section 5 for the cube of a path with 6 to 9 vertices, and the small cases of Sections 4.1 and 4.2. Each file is self-contained (it imports only Mathlib). The compiler output of each file is in `build.log`.

## What is proved

All statements below are accepted by the Lean kernel; each depends on no axioms other than `propext`, `Classical.choice` and `Quot.sound` (see `build.log`).

| Lean name | Paper | Meaning |
|---|---|---|
| `B7.main_theorem` (`B7.lean`) | Theorem 1 | B7 has no drawing on the 7x8 grid and none on the 8x7 grid, it has a drawing on the 7x9 grid, and every grid (w columns, h rows) on which B7 has a drawing has w + h >= 16. |
| `B7.main_theorem_geom` (`B7.lean`) | Theorem 1 | The same four statements for the definition of a drawing by real segments. |
| `B7.fig2_isDrawing` (`B7.lean`) | Figure 2 | The placement of Figure 2 is a drawing of B7 on the 7x9 grid. |
| `B7.isDrawing_iff_geom` (`B7.lean`) | Section 2 | For every loopless symmetric graph, the definition of a drawing by integer tests (`IsDrawing`) and the definition by real segments (`IsDrawingGeom`) are equivalent. The same theorem is repeated as `Grid.isDrawing_iff_geom` in `PN3.lean`. |
| `Grid.lemma5_nested_drawing` (`PN3.lean`) | Lemma 5, "if" | If p_0, ..., p_{n-1} (n >= 3) is a nested sequence of points of the w x h grid, then vertex j at p_j is a drawing of P_n^3 with outer face 012 on that grid. |
| `Grid.lemma5_drawing_nested` (`PN3.lean`) | Lemma 5, "only if" | In every drawing of P_n^3 (n >= 3) with outer face 012, the points of the vertices 0, ..., n-1 form a nested sequence. |
| `Grid.lemma5` (`PN3.lean`) | Lemma 5 | A placement of the vertices of P_n^3 on the w x h grid is a drawing with outer face 012 if and only if its sequence of points is nested (and lies on the grid). |
| `Grid.theorem2` (`PN3.lean`) | Theorem 2 | For every n >= 3, the placement `cpt n` (the coordinates u_i, v_i, w_i of the proof of Theorem 2, in the order of the proof) is a drawing of P_n^3 with outer face 012 on the grid with n columns and n + floor(n/3) - 1 rows. |
| `Grid.theorem2_lines` (`PN3.lean`) | Theorem 2 | For every n >= 3, P_n^3 has a drawing with outer face 012 on some grid with w + h = 2n + floor(n/3) - 1. |
| `Grid.theorem2_geom` (`PN3.lean`) | Theorem 2 | The drawing of `Grid.theorem2` satisfies the definition by real segments. |
| `Grid.pn3_no_6x6`, `Grid.pn3_no_7x7`, `Grid.pn3_no_8x8`, `Grid.pn3_no_9x9`, `Grid.pn3_no_9x10`, `Grid.pn3_no_10x9` (`PN3.lean`) | Section 5, computations | P_n^3 has no drawing with outer face 012 on the 6x6 grid (n = 6), the 7x7 grid (n = 7), the 8x8 grid (n = 8), the 9x9, 9x10 and 10x9 grids (n = 9). |
| `Grid.pn3_lower` (`PN3.lean`) | Section 5, computations | For 3 <= n <= 9, every grid (w columns, h rows) on which P_n^3 has a drawing with outer face 012 has w + h >= 2n + floor(n/3) - 1. This excludes every grid with fewer grid lines, of every shape. |
| `Grid.pn3_exact` (`PN3.lean`) | Section 5, "needs exactly" | For 3 <= n <= 9, the least number of grid lines of a grid on which P_n^3 has a drawing with outer face 012 is 2n + floor(n/3) - 1. |
| `Grid.oct_no_6x6` (`Controls.lean`) | Section 4.1 | The octahedron has no drawing on the 6x6 grid. |
| `Grid.oct_drawing_6x7` (`Controls.lean`) | Section 4.1 | The octahedron has a drawing on the 6x7 grid (explicit placement `octPos`). |
| `Grid.oct_lines` (`Controls.lean`) | Section 1 / 4.1 | The octahedron has a drawing on the 6x7 grid, and every grid on which it has a drawing has w + h >= 13. |
| `Grid.tN_G_drawing` (`Controls.lean`) | Section 4.2 | For each listed triangulation with N vertices (3 <= N <= 8), given by its edge list `tN_G`, the placement `tN_G_pos` is a drawing on the grid with N columns and N + 1 rows. The lists contain one triangulation with 3, 4 and 5 vertices, two with 6, the four with 7 vertices other than B7, and the thirteen with 8 vertices that have such a drawing. |
| `Grid.tN_simple` (`Controls.lean`) | Section 4.2 | Each listed edge list with N vertices is a simple graph on 0, ..., N-1 with 3N - 6 edges. |

## Definitions and their correspondence to the paper

Lean expressions are transcribed in ASCII here (`Int`, `Real`, `Nat`, `x`, `->`, `forall`, `<=` stand for the Lean symbols).

| Paper | Lean |
|---|---|
| point of Z^2; or(a,b,q) = (b_x-a_x)(q_y-a_y) - (b_y-a_y)(q_x-a_x) (Section 2) | `Pt := Int x Int`; `orient a b q` |
| the w x h grid: integer points with 0 <= x <= w-1, 0 <= y <= h-1; w + h grid lines | clause 1 of `IsDrawing adj w h pos`; the number of grid lines appears as `w + h` |
| drawing: planar straight-line non-aligned drawing (Section 2): distinct x-coordinates, distinct y-coordinates, each edge the closed segment between its end points, two edges meet only in a common end vertex, no vertex on an edge that is not incident to it | `IsDrawingGeom adj w h pos`, with Mathlib's closed segments `segment Real` in `Real x Real`; equivalently `IsDrawing adj w h pos`, with exact integer tests (`OnSeg`, `SegMeet`, `Overlap`); the two are equivalent by `isDrawing_iff_geom` |
| "needs N grid lines": every grid with a drawing has at least N grid lines | a statement of the form `forall w h pos, IsDrawing adj w h pos -> N <= w + h` |
| B7, edges 01, 02, 03, 12, 13, 14, 15, 23, 24, 25, 26, 34, 36, 45, 46 (Section 2) | `B7.edges`, `B7.adj` |
| q strictly inside the triangle abc: or(a,b,q), or(b,c,q), or(c,a,q) nonzero with the same sign (Section 2) | `StrictIn a b c q` (integers); `OT a b c` is the corresponding open triangle in `Real x Real` |
| P_n^3: vertices 0, ..., n-1, i and j adjacent iff 1 <= abs(i-j) <= 3 (Section 5) | `P3adj n` on `Fin n` |
| drawing of P_n^3 with outer face 012 (Section 5) | `DrawingOuter012 n w h pos`: `IsDrawing (P3adj n) w h pos`, and every vertex other than 0, 1, 2 is strictly inside the triangle of the points of 0, 1, 2 |
| nested sequence p_0, ..., p_{n-1} (Section 5) | `Nested n p`, for `p : Nat -> Pt` |
| the coordinates of the proof of Theorem 2: n = 3k + r, u_i = (i,i), v_i = (C-i, A+i), w_i = (A+i, M-2i) | `uP`, `vP`, `wP`, the sequence `seqP k r`, and `cpt n = seqP (n/3) (n%3)` |
| octahedron (Sections 1 and 4.1) | `octAdj`: vertices 0, ..., 5, all pairs adjacent except 01, 23, 45 |
| triangulation with N vertices, by edge list | `edgeAdj (k := N) E` for an edge list `E` of pairs of natural numbers |

The paper defines a drawing of P_n^3 with outer face 012 as a drawing whose outer face is bounded by the cycle 012. Faces are not defined in the Lean files. `DrawingOuter012` uses the condition that every other vertex lies strictly inside the triangle of 0, 1, 2. The two agree: by Lemma 1(ii), which the paper applies to every triangulation with at least four vertices (Section 5, first paragraph), in a drawing whose outer face is bounded by 012 every other vertex is strictly inside the triangle of 0, 1, 2; conversely, if every other vertex is strictly inside this triangle, then the whole drawing lies in the closed triangle, whose sides are the edges 01, 12, 02, so the outer face is the exterior of the triangle. This equivalence is an argument about faces and is not checked by Lean. For n = 3 the condition is empty, and a drawing of the triangle has the triangle 012 as its outer face. Lemma 5 is proved in Lean for `DrawingOuter012`.

## How the results are proved

- Theorem 1 (`B7.lean`) is proved by an exhaustive backtracking search over placements of B7 on the 7x8 grid, proved complete in Lean and evaluated by the Lean kernel (896 cases); it does not follow the proof of Section 3.
- Lemma 5, "if" (`lemma5_nested_drawing`), follows the paper's proof: by induction on j, the open triangles of the faces created so far are pairwise disjoint and contain no vertex and no point of an edge, and the new vertex lies in the face (j-3)(j-2)(j-1).
- Lemma 5, "only if" (`lemma5_drawing_nested`), follows the paper's proof, by induction on j: p_{j-1} is strictly inside the triangle of p_{j-4}, p_{j-3}, p_{j-2}, and these three points together with p_{j-1} divide it into three open triangles and three segments. If p_j lies in one of the two open triangles other than the one of p_{j-3}, p_{j-2}, p_{j-1}, then the edge from p_j to its neighbour outside that triangle leaves the triangle through a side, which is an edge without a common end vertex; if p_j lies on one of the three segments, it lies on an edge; if p_j lies outside the triangle of p_{j-4}, p_{j-3}, p_{j-2}, then the edge from p_j to p_{j-1} leaves that triangle through a side. Each case contradicts planarity.
- Theorem 2 (`theorem2`) follows the paper's proof: the columns and rows of the points are distinct and lie in the grid, the orientation values (a) to (e) of the proof are positive, and Lemma 5 ("if") turns the nested sequence into a drawing. The orientation values are polynomial in k, r, i and are checked symbolically for all n, not by evaluation.
- The lower bounds for n = 6, ..., 9 (`pn3_no_*`) use a backtracking search over placements of the vertices 0, 1, 2, ... in this order. A placement of vertex j is kept only if it uses a new column and a new row, is strictly inside the triangle of j-3, j-2, j-1 (for j >= 3), and leaves enough free columns and free rows in the bounding box of the triangle of j-2, j-1, j for the remaining vertices; the corners 0, 1, 2 must span at least n columns and n rows. After reflections and a translation one of the corners 0, 1, 2 is at (0,0) (`normalize`). `search_of_drawing` proves, using Lemma 5 ("only if"), that every drawing with outer face 012 makes the search succeed; the theorems of Part 6 of `PN3.lean` show by kernel evaluation that it fails on the 6x6, 7x7, 8x8 and 9x10 grids. The 9x9 grid follows from the 9x10 grid, and the 10x9 grid by exchanging the coordinates.
- The octahedron on the 6x6 grid (`oct_no_6x6`) uses the same kind of search with the planarity tests of the definition: on the 6x6 grid every column is used, so after an automorphism of the octahedron vertex 0 is in column 0, and after a reflection it is in the lower half.
- The drawings of Sections 4.1 and 4.2 (`oct_drawing_6x7`, `tN_G_drawing`) are checked by evaluating the definition `IsDrawing` in the kernel.

## What is NOT formalized

- The proof of Theorem 1 in Section 3: Lemmas 1 to 4, the reduction to 80 outer triangles, Table 1, the point sets S_0, ..., S_10 and Table 2. `B7.lean` proves the statement of Theorem 1, not these intermediate steps.
- Lemma 1 in general (faces of drawings of triangulations) and the notion of a face; the equivalence between "outer face bounded by 012" and `DrawingOuter012` explained above; Whitney's theorem.
- That B7 is obtained from K4 by stacking, that it is a triangulation, and the remark that Theorem 1 holds for every embedding (the definitions mention no embedding, so this is automatic).
- Section 4.1: the counts of labelled drawings (552 drawings of B7 on the 7x9 grid, 192 drawings of the octahedron on the 6x7 grid) and of drawings up to relabelling; the statements about `b7_check.py`.
- Section 4.2: the enumeration of triangulations (that the edge lists of `Controls.lean` are all triangulations with at most 8 vertices up to isomorphism, that they are pairwise non-isomorphic, and that they are triangulations beyond having 3n - 6 edges and a drawing); that B7 is the only triangulation with at most 7 vertices without a drawing on the n x (n+1) grid; that the remaining triangulation with 8 vertices has no drawing on the 8x9 grid; the census table for 8 to 14 vertices; the statements about the n x (n+2) and (n+1) x (n+1) grids.
- Section 5: the lower bounds for 10 <= n <= 18; the results with the outer face free (P_6^3 on 6x6, P_n^3 on n x (n+1) but not n x n for 7 <= n <= 13); the statement that P_n^3 with outer face 012 is a nested-triangle graph; the remark that the drawing of Theorem 2 is the one of Biedl and Pennarun; Conjecture 1.
- Section 6 (open questions), the Apollonian network with 16 vertices, and all statements about the literature.

## Versions

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## How to re-check

In a Lean project whose `lean-toolchain` is `leanprover/lean4:v4.36.0` and that depends on Mathlib at the revision above (with the compiled Mathlib cache), place the three `.lean` files in a folder `F` of the project and run, from the project folder, for each file:

```
lake env lean F/B7.lean
lake env lean F/PN3.lean
lake env lean F/Controls.lean
```

Expected: exit status 0, no errors or warnings, and only `#print axioms` lines, each listing `[propext, Classical.choice, Quot.sound]` or no axioms. The files contain no `sorry`, no `admit`, no `axiom` declaration, no `native_decide` and no `unsafe` code; finite computations use `decide +kernel`, which asks the Lean kernel to evaluate a decision procedure and adds no axiom. The option `Elab.async false` in each file makes Lean check the theorems one after the other, which keeps the memory use low. Wall times and peak memory of the recorded runs are in `build.log`.

## Files

- `B7.lean`: Theorem 1.
- `PN3.lean`: Lemma 5, Theorem 2, and the lower bounds for P_n^3 with outer face 012, 3 <= n <= 9.
- `Controls.lean`: the octahedron on the 6x6 and 6x7 grids, and drawings of the triangulations with at most 8 vertices on the n x (n+1) grid.
- `build.log`: compiler output of each file, with its SHA-256, the command, exit status, wall time and peak memory.
- `README.md`: this file.

Each of `PN3.lean` and `Controls.lean` begins with an unchanged copy of the definitions of `B7.lean` and of the general lemmas it uses (namespace `Grid` instead of `B7`; `Controls.lean` omits the real-segment part), so that each file can be checked on its own.
