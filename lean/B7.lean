import Mathlib.Tactic
import Mathlib.Analysis.Convex.Segment

/-!
# The graph B7 and planar straight-line non-aligned grid drawings

See README.md in this folder for a plain-language description.
Everything is checked by the Lean kernel alone (kernel evaluation via `decide +kernel`).
-/

namespace B7

/-! ## Part 1. Definitions (the specification) -/

/-- A point with integer coordinates `(x, y)`. -/
abbrev Pt := ℤ × ℤ

/-- `or(a,b,q) = (b_x-a_x)(q_y-a_y) - (b_y-a_y)(q_x-a_x)`, as in Section 2 of the paper. -/
def orient (a b c : Pt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `p` lies on the closed segment `ab`: collinear with `a, b` and inside the bounding box. -/
def OnSeg (a b p : Pt) : Prop :=
  orient a b p = 0 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

/-- The closed segments `ab` and `cd` have a common point (for `a ≠ b`, `c ≠ d`).
If all four points are collinear, this happens iff an end point of one segment lies on the
other segment; otherwise iff `c, d` are not strictly on the same side of line `ab` and
`a, b` are not strictly on the same side of line `cd`. -/
def SegMeet (a b c d : Pt) : Prop :=
  if orient a b c = 0 ∧ orient a b d = 0 then
    OnSeg a b c ∨ OnSeg a b d ∨ OnSeg c d a ∨ OnSeg c d b
  else
    orient a b c * orient a b d ≤ 0 ∧ orient c d a * orient c d b ≤ 0

/-- The closed segments `ab` and `ad` (with `b ≠ a`, `d ≠ a`) have a common point other than
`a`: the vectors `b - a` and `d - a` are parallel and point in the same direction. -/
def Overlap (a b d : Pt) : Prop :=
  orient a b d = 0 ∧ 0 < (b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)

/-- `pos` is a planar straight-line non-aligned drawing, on the grid with `w` columns
`x = 0..w-1` and `h` rows `y = 0..h-1`, of the graph on `V` with (symmetric) adjacency `adj`.

1. every vertex is a grid point;
2. no two vertices share a column; 3. no two vertices share a row
   (so in particular the vertices are mapped to distinct points);
4. no vertex lies on an edge that is not incident to it;
5. two edges without a common end vertex have no common point;
6. two distinct edges with a common end vertex `a` have no common point other than `a`. -/
def IsDrawing {V : Type} (adj : V → V → Prop) (w h : ℕ) (pos : V → Pt) : Prop :=
  (∀ v, 0 ≤ (pos v).1 ∧ (pos v).1 < w ∧ 0 ≤ (pos v).2 ∧ (pos v).2 < h) ∧
  (∀ u v, u ≠ v → (pos u).1 ≠ (pos v).1) ∧
  (∀ u v, u ≠ v → (pos u).2 ≠ (pos v).2) ∧
  (∀ u v t, adj u v → t ≠ u → t ≠ v → ¬ OnSeg (pos u) (pos v) (pos t)) ∧
  (∀ a b c d, adj a b → adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ¬ SegMeet (pos a) (pos b) (pos c) (pos d)) ∧
  (∀ a b d, adj a b → adj a d → b ≠ d → ¬ Overlap (pos a) (pos b) (pos d))

instance (a b p : Pt) : Decidable (OnSeg a b p) := by unfold OnSeg; infer_instance
instance (a b c d : Pt) : Decidable (SegMeet a b c d) := by unfold SegMeet; infer_instance
instance (a b d : Pt) : Decidable (Overlap a b d) := by unfold Overlap; infer_instance
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (w h : ℕ) (pos : V → Pt) : Decidable (IsDrawing adj w h pos) := by
  unfold IsDrawing; infer_instance

/-- The 15 edges of `B7` (Section 2 of the paper). -/
def edges : List (Fin 7 × Fin 7) :=
  [(0,1), (0,2), (0,3), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (2,6),
   (3,4), (3,6), (4,5), (4,6)]

/-- Adjacency in `B7`: `uv` or `vu` is in the edge list. -/
def adj (u v : Fin 7) : Prop := (u, v) ∈ edges ∨ (v, u) ∈ edges

instance : DecidableRel adj := fun u v => by unfold adj; infer_instance

/-- The placement of Figure 2: vertices `0..6` at
`(0,0), (2,8), (6,1), (1,3), (3,5), (4,4), (5,2)`. -/
def fig2 : Fin 7 → Pt := ![(0,0), (2,8), (6,1), (1,3), (3,5), (4,4), (5,2)]

/-! ## Part 2. The drawing of Figure 2 on the 7 x 9 grid -/

/-- **T1.** Figure 2 is a planar straight-line non-aligned drawing of `B7` on the `7 × 9` grid. -/
theorem fig2_isDrawing : IsDrawing adj 7 9 fig2 := by decide +kernel

/-! ## Part 3. No drawing on the 7 x 8 grid: a verified exhaustive search

### The checker (natural-number arithmetic, evaluated by the kernel) -/

def neq (a b : ℕ) : Bool := !(Nat.beq a b)

/-- sign code of `L - R`: 0 negative, 1 zero, 2 positive -/
def sg (L R : ℕ) : ℕ := cond (Nat.blt L R) 0 (cond (Nat.blt R L) 2 1)

def oriN (ax ay bx by' cx cy : ℕ) : ℕ :=
  sg (bx * cy + ay * cx + ax * by') (ay * bx + ax * cy + by' * cx)

def btw (a b p : ℕ) : Bool := (Nat.ble a p && Nat.ble p b) || (Nat.ble b p && Nat.ble p a)

def onN (ax ay bx by' px py : ℕ) : Bool :=
  btw ax bx px && btw ay by' py && Nat.beq (oriN ax ay bx by' px py) 1

def opp (s t : ℕ) : Bool := Nat.beq s 1 || Nat.beq t 1 || Nat.beq (s + t) 2

def crossN (ax ay bx by' cx cy dx dy : ℕ) : Bool :=
  neq (oriN ax ay bx by' cx cy) (oriN ax ay bx by' dx dy) &&
  opp (oriN cx cy dx dy ax ay) (oriN cx cy dx dy bx by')

def chk (w h : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], x, y =>
      Nat.ble (2 * x + 1) w &&
      Nat.ble (2 * y + 1) h
  | [(x2, y2)], x, y =>
      neq x2 x &&
      neq y2 y
  | [(x1, y1), (x2, y2)], x, y =>
      Nat.blt x1 x &&
      neq x2 x &&
      neq x1 x &&
      neq y2 y &&
      neq y1 y &&
      !onN x1 y1 x2 y2 x y &&
      !onN x y x1 y1 x2 y2 &&
      !onN x y x2 y2 x1 y1
  | [(x3, y3), (x1, y1), (x2, y2)], x, y =>
      Nat.blt x3 x &&
      neq x2 x &&
      neq x1 x &&
      neq x3 x &&
      neq y2 y &&
      neq y1 y &&
      neq y3 y &&
      !onN x1 y1 x2 y2 x y &&
      !onN x1 y1 x3 y3 x y &&
      !onN x2 y2 x3 y3 x y &&
      !onN x y x1 y1 x2 y2 &&
      !onN x y x1 y1 x3 y3 &&
      !onN x y x2 y2 x1 y1 &&
      !onN x y x2 y2 x3 y3 &&
      !onN x y x3 y3 x2 y2 &&
      !onN x y x3 y3 x1 y1 &&
      !crossN x y x1 y1 x2 y2 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x3 y3 &&
      !crossN x y x3 y3 x1 y1 x2 y2
  | [(x4, y4), (x3, y3), (x1, y1), (x2, y2)], x, y =>
      neq x2 x &&
      neq x1 x &&
      neq x3 x &&
      neq x4 x &&
      neq y2 y &&
      neq y1 y &&
      neq y3 y &&
      neq y4 y &&
      !onN x1 y1 x2 y2 x y &&
      !onN x1 y1 x3 y3 x y &&
      !onN x1 y1 x4 y4 x y &&
      !onN x2 y2 x3 y3 x y &&
      !onN x2 y2 x4 y4 x y &&
      !onN x3 y3 x4 y4 x y &&
      !onN x y x1 y1 x2 y2 &&
      !onN x y x1 y1 x3 y3 &&
      !onN x y x1 y1 x4 y4 &&
      !onN x y x2 y2 x1 y1 &&
      !onN x y x2 y2 x3 y3 &&
      !onN x y x2 y2 x4 y4 &&
      !onN x y x3 y3 x2 y2 &&
      !onN x y x3 y3 x1 y1 &&
      !onN x y x3 y3 x4 y4 &&
      !crossN x y x1 y1 x2 y2 x3 y3 &&
      !crossN x y x1 y1 x2 y2 x4 y4 &&
      !crossN x y x1 y1 x3 y3 x4 y4 &&
      !crossN x y x2 y2 x1 y1 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x4 y4 &&
      !crossN x y x2 y2 x3 y3 x4 y4 &&
      !crossN x y x3 y3 x1 y1 x2 y2 &&
      !crossN x y x3 y3 x1 y1 x4 y4 &&
      !crossN x y x3 y3 x2 y2 x4 y4
  | [(x0, y0), (x4, y4), (x3, y3), (x1, y1), (x2, y2)], x, y =>
      neq x2 x &&
      neq x1 x &&
      neq x3 x &&
      neq x4 x &&
      neq x0 x &&
      neq y2 y &&
      neq y1 y &&
      neq y3 y &&
      neq y4 y &&
      neq y0 y &&
      !onN x0 y0 x1 y1 x y &&
      !onN x0 y0 x2 y2 x y &&
      !onN x0 y0 x3 y3 x y &&
      !onN x1 y1 x2 y2 x y &&
      !onN x1 y1 x3 y3 x y &&
      !onN x1 y1 x4 y4 x y &&
      !onN x2 y2 x3 y3 x y &&
      !onN x2 y2 x4 y4 x y &&
      !onN x3 y3 x4 y4 x y &&
      !onN x y x1 y1 x2 y2 &&
      !onN x y x1 y1 x3 y3 &&
      !onN x y x1 y1 x4 y4 &&
      !onN x y x1 y1 x0 y0 &&
      !onN x y x2 y2 x1 y1 &&
      !onN x y x2 y2 x3 y3 &&
      !onN x y x2 y2 x4 y4 &&
      !onN x y x2 y2 x0 y0 &&
      !onN x y x4 y4 x2 y2 &&
      !onN x y x4 y4 x1 y1 &&
      !onN x y x4 y4 x3 y3 &&
      !onN x y x4 y4 x0 y0 &&
      !crossN x y x1 y1 x0 y0 x2 y2 &&
      !crossN x y x1 y1 x0 y0 x3 y3 &&
      !crossN x y x1 y1 x2 y2 x3 y3 &&
      !crossN x y x1 y1 x2 y2 x4 y4 &&
      !crossN x y x1 y1 x3 y3 x4 y4 &&
      !crossN x y x2 y2 x0 y0 x1 y1 &&
      !crossN x y x2 y2 x0 y0 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x4 y4 &&
      !crossN x y x2 y2 x3 y3 x4 y4 &&
      !crossN x y x4 y4 x0 y0 x1 y1 &&
      !crossN x y x4 y4 x0 y0 x2 y2 &&
      !crossN x y x4 y4 x0 y0 x3 y3 &&
      !crossN x y x4 y4 x1 y1 x2 y2 &&
      !crossN x y x4 y4 x1 y1 x3 y3 &&
      !crossN x y x4 y4 x2 y2 x3 y3
  | [(x5, y5), (x0, y0), (x4, y4), (x3, y3), (x1, y1), (x2, y2)], x, y =>
      neq x2 x &&
      neq x1 x &&
      neq x3 x &&
      neq x4 x &&
      neq x0 x &&
      neq x5 x &&
      neq y2 y &&
      neq y1 y &&
      neq y3 y &&
      neq y4 y &&
      neq y0 y &&
      neq y5 y &&
      !onN x0 y0 x1 y1 x y &&
      !onN x0 y0 x2 y2 x y &&
      !onN x0 y0 x3 y3 x y &&
      !onN x1 y1 x2 y2 x y &&
      !onN x1 y1 x3 y3 x y &&
      !onN x1 y1 x4 y4 x y &&
      !onN x1 y1 x5 y5 x y &&
      !onN x2 y2 x3 y3 x y &&
      !onN x2 y2 x4 y4 x y &&
      !onN x2 y2 x5 y5 x y &&
      !onN x3 y3 x4 y4 x y &&
      !onN x4 y4 x5 y5 x y &&
      !onN x y x2 y2 x1 y1 &&
      !onN x y x2 y2 x3 y3 &&
      !onN x y x2 y2 x4 y4 &&
      !onN x y x2 y2 x0 y0 &&
      !onN x y x2 y2 x5 y5 &&
      !onN x y x3 y3 x2 y2 &&
      !onN x y x3 y3 x1 y1 &&
      !onN x y x3 y3 x4 y4 &&
      !onN x y x3 y3 x0 y0 &&
      !onN x y x3 y3 x5 y5 &&
      !onN x y x4 y4 x2 y2 &&
      !onN x y x4 y4 x1 y1 &&
      !onN x y x4 y4 x3 y3 &&
      !onN x y x4 y4 x0 y0 &&
      !onN x y x4 y4 x5 y5 &&
      !crossN x y x2 y2 x0 y0 x1 y1 &&
      !crossN x y x2 y2 x0 y0 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x3 y3 &&
      !crossN x y x2 y2 x1 y1 x4 y4 &&
      !crossN x y x2 y2 x1 y1 x5 y5 &&
      !crossN x y x2 y2 x3 y3 x4 y4 &&
      !crossN x y x2 y2 x4 y4 x5 y5 &&
      !crossN x y x3 y3 x0 y0 x1 y1 &&
      !crossN x y x3 y3 x0 y0 x2 y2 &&
      !crossN x y x3 y3 x1 y1 x2 y2 &&
      !crossN x y x3 y3 x1 y1 x4 y4 &&
      !crossN x y x3 y3 x1 y1 x5 y5 &&
      !crossN x y x3 y3 x2 y2 x4 y4 &&
      !crossN x y x3 y3 x2 y2 x5 y5 &&
      !crossN x y x3 y3 x4 y4 x5 y5 &&
      !crossN x y x4 y4 x0 y0 x1 y1 &&
      !crossN x y x4 y4 x0 y0 x2 y2 &&
      !crossN x y x4 y4 x0 y0 x3 y3 &&
      !crossN x y x4 y4 x1 y1 x2 y2 &&
      !crossN x y x4 y4 x1 y1 x3 y3 &&
      !crossN x y x4 y4 x1 y1 x5 y5 &&
      !crossN x y x4 y4 x2 y2 x3 y3 &&
      !crossN x y x4 y4 x2 y2 x5 y5
  | _, _, _ => false

/-- One column of the backtracking: try every row `y` for the next vertex in column `x`. -/
def searchY (w h : ℕ) (rest : List (ℕ × ℕ) → Bool) (acc : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  (List.range h).any fun y => chk w h acc x y && rest ((x, y) :: acc)

/-- Backtracking: `search w h n acc` is `true` iff the partial placement `acc` (most recent
vertex first) can be extended by `n` more vertices, each passing `chk`. -/
def search (w h : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | n + 1, acc => (List.range w).any fun x => searchY w h (search w h n) acc x

set_option linter.unusedSimpArgs false

/-! ### Soundness of the integer tests -/

/-- natural-number point as an integer point -/
def pt (x y : ℕ) : Pt := ((x : ℤ), (y : ℤ))

/-- sign code of an integer: 0 negative, 1 zero, 2 positive -/
def sgI (z : ℤ) : ℕ := if z < 0 then 0 else if z = 0 then 1 else 2

lemma sg_eq (l r : ℕ) : sg l r = sgI ((l : ℤ) - r) := by
  unfold sg sgI
  simp only [Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

lemma orient_pt (ax ay bx by' cx cy : ℕ) :
    orient (pt ax ay) (pt bx by') (pt cx cy) =
      ((bx * cy + ay * cx + ax * by' : ℕ) : ℤ) - ((ay * bx + ax * cy + by' * cx : ℕ) : ℤ) := by
  simp only [orient, pt]; push_cast; ring

lemma oriN_eq (ax ay bx by' cx cy : ℕ) :
    oriN ax ay bx by' cx cy = sgI (orient (pt ax ay) (pt bx by') (pt cx cy)) := by
  rw [orient_pt, ← sg_eq]; rfl

lemma sgI_cases (u : ℤ) :
    (u < 0 ∧ sgI u = 0) ∨ (u = 0 ∧ sgI u = 1) ∨ (0 < u ∧ sgI u = 2) := by
  unfold sgI; split_ifs <;> omega

lemma opp_sgI {u v : ℤ} : opp (sgI u) (sgI v) = true → u * v ≤ 0 := by
  rcases sgI_cases u with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, eu⟩ <;>
  rcases sgI_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩ | ⟨hv, ev⟩ <;>
  rw [eu, ev] <;> intro h <;>
  first
    | exact absurd h (by decide)
    | exact mul_nonpos_iff.2 (by omega)

lemma neq_sgI {u v : ℤ} : neq (sgI u) (sgI v) = true → ¬ (u = 0 ∧ v = 0) ∧ u * v ≤ 0 := by
  rcases sgI_cases u with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, eu⟩ <;>
  rcases sgI_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩ | ⟨hv, ev⟩ <;>
  rw [eu, ev] <;> intro h <;>
  first
    | exact absurd h (by decide)
    | exact ⟨by omega, mul_nonpos_iff.2 (by omega)⟩

lemma crossN_sound {ax ay bx by' cx cy dx dy : ℕ}
    (h : crossN ax ay bx by' cx cy dx dy = true) :
    SegMeet (pt ax ay) (pt bx by') (pt cx cy) (pt dx dy) := by
  unfold crossN at h
  rw [oriN_eq, oriN_eq, oriN_eq, oriN_eq, Bool.and_eq_true] at h
  have h1 := neq_sgI h.1
  unfold SegMeet
  split_ifs with hc
  · exact absurd hc h1.1
  · exact ⟨h1.2, opp_sgI h.2⟩

lemma btw_sound {a b p : ℕ} (h : btw a b p = true) :
    min (a : ℤ) b ≤ p ∧ (p : ℤ) ≤ max (a : ℤ) b := by
  unfold btw at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rw [min_le_iff, le_max_iff]
  omega

lemma onN_sound {ax ay bx by' px py : ℕ} (h : onN ax ay bx by' px py = true) :
    OnSeg (pt ax ay) (pt bx by') (pt px py) := by
  unfold onN at h
  rw [oriN_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h0 : orient (pt ax ay) (pt bx by') (pt px py) = 0 := by
    rcases sgI_cases (orient (pt ax ay) (pt bx by') (pt px py)) with ⟨_, e⟩ | ⟨e0, _⟩ | ⟨_, e⟩
    · rw [e] at h3; exact absurd h3 (by decide)
    · exact e0
    · rw [e] at h3; exact absurd h3 (by decide)
  exact ⟨h0, (btw_sound h1).1, (btw_sound h1).2, (btw_sound h2).1, (btw_sound h2).2⟩

lemma neq_true {a b : ℕ} (h : a ≠ b) : neq a b = true := by
  unfold neq
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  exact h

/-! ### Soundness of the search -/

lemma search_step {w h n : ℕ} {acc : List (ℕ × ℕ)} {x y : ℕ} (hx : x < w) (hy : y < h)
    (hc : chk w h acc x y = true) (hs : search w h n ((x, y) :: acc) = true) :
    search w h (n + 1) acc = true := by
  simp only [search, searchY, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨x, hx, y, hy, hc, hs⟩

lemma searchY_step {w h n : ℕ} {acc : List (ℕ × ℕ)} {x y : ℕ} (hy : y < h)
    (hc : chk w h acc x y = true) (hs : search w h n ((x, y) :: acc) = true) :
    searchY w h (search w h n) acc x = true := by
  simp only [searchY, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨y, hy, hc, hs⟩

/-- If natural-number coordinates `X, Y` pass every test implied by the definition of a
drawing, and satisfy the symmetry-breaking inequalities `X 1 < X 3 < X 4`, then the search
started from the hub (vertex 2) with vertex 1 in column `X 1` succeeds. -/
theorem search_complete (w h : ℕ) (X Y : Fin 7 → ℕ)
    (hXw : ∀ v, X v < w) (hYh : ∀ v, Y v < h)
    (hx : ∀ u v, u ≠ v → neq (X u) (X v) = true)
    (hy : ∀ u v, u ≠ v → neq (Y u) (Y v) = true)
    (hon : ∀ u v t, adj u v → t ≠ u → t ≠ v →
      onN (X u) (Y u) (X v) (Y v) (X t) (Y t) = false)
    (hcr : ∀ a b c d, adj a b → adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      crossN (X a) (Y a) (X b) (Y b) (X c) (Y c) (X d) (Y d) = false)
    (h13 : Nat.blt (X 1) (X 3) = true) (h34 : Nat.blt (X 3) (X 4) = true) :
    searchY w h (search w h 5) [(X 2, Y 2)] (X 1) = true := by
  refine searchY_step (hYh 1) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  refine search_step (hXw 3) (hYh 3) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  refine search_step (hXw 4) (hYh 4) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  refine search_step (hXw 0) (hYh 0) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  refine search_step (hXw 5) (hYh 5) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  refine search_step (hXw 6) (hYh 6) ?_ ?_
  · simp (disch := decide) only [chk, hx, hy, hon, hcr, h13, h34, Bool.not_false,
      Bool.and_self, Bool.and_true]
  rfl

/-! ### Symmetries of drawings -/

/-- Relabelling the vertices by an injective adjacency-preserving map. -/
lemma IsDrawing.relabel {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) (σ : V → V) (hinj : Function.Injective σ)
    (hadj : ∀ u v, adj u v → adj (σ u) (σ v)) : IsDrawing adj w h (pos ∘ σ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  refine ⟨fun v => h1 _, fun u v huv => h2 _ _ (hinj.ne huv), fun u v huv => h3 _ _ (hinj.ne huv),
    fun u v t e htu htv => h4 _ _ _ (hadj _ _ e) (hinj.ne htu) (hinj.ne htv),
    fun a b c d e f n1 n2 n3 n4 => h5 _ _ _ _ (hadj _ _ e) (hadj _ _ f) (hinj.ne n1) (hinj.ne n2)
      (hinj.ne n3) (hinj.ne n4),
    fun a b d e f n => h6 _ _ _ (hadj _ _ e) (hadj _ _ f) (hinj.ne n)⟩

/-- The three planarity conditions are preserved by any map `F` of the plane that negates
`orient` and preserves `OnSeg` and `Overlap`. -/
lemma planar_map {V : Type} {adj : V → V → Prop} {pos : V → Pt} (F : Pt → Pt)
    (hO : ∀ a b c, orient (F a) (F b) (F c) = - orient a b c)
    (hS : ∀ a b p, OnSeg (F a) (F b) (F p) ↔ OnSeg a b p)
    (hV : ∀ a b d, Overlap (F a) (F b) (F d) ↔ Overlap a b d)
    (h4 : ∀ u v t, adj u v → t ≠ u → t ≠ v → ¬ OnSeg (pos u) (pos v) (pos t))
    (h5 : ∀ a b c d, adj a b → adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ¬ SegMeet (pos a) (pos b) (pos c) (pos d))
    (h6 : ∀ a b d, adj a b → adj a d → b ≠ d → ¬ Overlap (pos a) (pos b) (pos d)) :
    (∀ u v t, adj u v → t ≠ u → t ≠ v → ¬ OnSeg (F (pos u)) (F (pos v)) (F (pos t))) ∧
    (∀ a b c d, adj a b → adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ¬ SegMeet (F (pos a)) (F (pos b)) (F (pos c)) (F (pos d))) ∧
    (∀ a b d, adj a b → adj a d → b ≠ d → ¬ Overlap (F (pos a)) (F (pos b)) (F (pos d))) := by
  have hM : ∀ a b c d, SegMeet (F a) (F b) (F c) (F d) ↔ SegMeet a b c d := by
    intro a b c d
    unfold SegMeet
    simp only [hO, hS, neg_eq_zero, neg_mul_neg]
  refine ⟨fun u v t e n1 n2 => ?_, fun a b c d e f n1 n2 n3 n4 => ?_, fun a b d e f n => ?_⟩
  · rw [hS]; exact h4 u v t e n1 n2
  · rw [hM]; exact h5 a b c d e f n1 n2 n3 n4
  · rw [hV]; exact h6 a b d e f n

/-- reflection `x ↦ c - x` -/
def flipX (c : ℤ) (a : Pt) : Pt := (c - a.1, a.2)
/-- reflection `y ↦ c - y` -/
def flipY (c : ℤ) (a : Pt) : Pt := (a.1, c - a.2)

lemma IsDrawing.flipX {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) : IsDrawing adj w h (fun v => B7.flipX (w - 1) (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c, orient (B7.flipX (w - 1) a) (B7.flipX (w - 1) b) (B7.flipX (w - 1) c)
      = - orient a b c := by
    intro a b c; simp only [orient, B7.flipX]; ring
  have hS : ∀ a b p, OnSeg (B7.flipX (w - 1) a) (B7.flipX (w - 1) b) (B7.flipX (w - 1) p)
      ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [B7.flipX, min_le_iff, le_max_iff, neg_eq_zero]
    omega
  have hV : ∀ a b d, Overlap (B7.flipX (w - 1) a) (B7.flipX (w - 1) b) (B7.flipX (w - 1) d)
      ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO, neg_eq_zero]
    have : (w - 1 - b.1 - (w - 1 - a.1)) * (w - 1 - d.1 - (w - 1 - a.1)) =
        (b.1 - a.1) * (d.1 - a.1) := by ring
    simp only [B7.flipX, this]
  obtain ⟨g4, g5, g6⟩ := planar_map (B7.flipX (w - 1)) hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => ?_, fun u v huv => h3 u v huv, g4, g5, g6⟩
  · have := h1 v; simp only [B7.flipX]; omega
  · have := h2 u v huv; simp only [B7.flipX]; omega

lemma IsDrawing.flipY {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) : IsDrawing adj w h (fun v => B7.flipY (h - 1) (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c, orient (B7.flipY (h - 1) a) (B7.flipY (h - 1) b) (B7.flipY (h - 1) c)
      = - orient a b c := by
    intro a b c; simp only [orient, B7.flipY]; ring
  have hS : ∀ a b p, OnSeg (B7.flipY (h - 1) a) (B7.flipY (h - 1) b) (B7.flipY (h - 1) p)
      ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [B7.flipY, min_le_iff, le_max_iff, neg_eq_zero]
    omega
  have hV : ∀ a b d, Overlap (B7.flipY (h - 1) a) (B7.flipY (h - 1) b) (B7.flipY (h - 1) d)
      ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO, neg_eq_zero]
    have : (h - 1 - b.2 - (h - 1 - a.2)) * (h - 1 - d.2 - (h - 1 - a.2)) =
        (b.2 - a.2) * (d.2 - a.2) := by ring
    simp only [B7.flipY, this]
  obtain ⟨g4, g5, g6⟩ := planar_map (B7.flipY (h - 1)) hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => h2 u v huv, fun u v huv => ?_, g4, g5, g6⟩
  · have := h1 v; simp only [B7.flipY]; omega
  · have := h3 u v huv; simp only [B7.flipY]; omega

/-- Exchanging the two coordinates turns a drawing on the `w × h` grid into one on the
`h × w` grid. -/
lemma IsDrawing.swap {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) : IsDrawing adj h w (fun v => Prod.swap (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c : Pt, orient a.swap b.swap c.swap = - orient a b c := by
    intro a b c; simp only [orient, Prod.fst_swap, Prod.snd_swap]; ring
  have hS : ∀ a b p : Pt, OnSeg a.swap b.swap p.swap ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [Prod.fst_swap, Prod.snd_swap, neg_eq_zero]
    tauto
  have hV : ∀ a b d : Pt, Overlap a.swap b.swap d.swap ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO, neg_eq_zero]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  obtain ⟨g4, g5, g6⟩ := planar_map Prod.swap hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => h3 u v huv, fun u v huv => h2 u v huv, g4, g5, g6⟩
  have := h1 v; simp only [Prod.fst_swap, Prod.snd_swap]; omega

/-! ### Symmetry breaking for B7 -/

/-- Some reflection of the drawing has the hub (vertex 2) in the lower left quarter. -/
lemma wlog_hub {w h : ℕ} {pos : Fin 7 → Pt} (hD : IsDrawing adj w h pos) :
    ∃ pos', IsDrawing adj w h pos' ∧ 2 * (pos' 2).1 + 1 ≤ w ∧ 2 * (pos' 2).2 + 1 ≤ h := by
  have hx : ∃ pos', IsDrawing adj w h pos' ∧ 2 * (pos' 2).1 + 1 ≤ w ∧
      ((pos' 2).2 = (pos 2).2) := by
    by_cases hc : 2 * (pos 2).1 + 1 ≤ w
    · exact ⟨pos, hD, hc, rfl⟩
    · refine ⟨_, hD.flipX, ?_, rfl⟩
      simp only [flipX]; omega
  obtain ⟨p1, hD1, hx1, -⟩ := hx
  by_cases hc : 2 * (p1 2).2 + 1 ≤ h
  · exact ⟨p1, hD1, hx1, hc⟩
  · refine ⟨_, hD1.flipY, ?_, ?_⟩
    · simpa only [flipY] using hx1
    · simp only [flipY]; omega

/-- Some automorphism of `B7` fixing the hub puts the other three `K4` vertices `1, 3, 4`
in increasing order of `x`-coordinate. -/
lemma wlog_order {w h : ℕ} {pos : Fin 7 → Pt} (hD : IsDrawing adj w h pos) :
    ∃ pos', IsDrawing adj w h pos' ∧ pos' 2 = pos 2 ∧
      (pos' 1).1 < (pos' 3).1 ∧ (pos' 3).1 < (pos' 4).1 := by
  have key : ∀ σ : Fin 7 → Fin 7, Function.Injective σ → (∀ u v, adj u v → adj (σ u) (σ v)) →
      σ 2 = 2 → (pos (σ 1)).1 < (pos (σ 3)).1 → (pos (σ 3)).1 < (pos (σ 4)).1 →
      ∃ pos', IsDrawing adj w h pos' ∧ pos' 2 = pos 2 ∧
        (pos' 1).1 < (pos' 3).1 ∧ (pos' 3).1 < (pos' 4).1 := by
    intro σ hinj hadj h2 h13 h34
    refine ⟨pos ∘ σ, hD.relabel σ hinj hadj, ?_, h13, h34⟩
    simp only [Function.comp_apply, h2]
  have n13 := hD.2.1 1 3 (by decide)
  have n14 := hD.2.1 1 4 (by decide)
  have n34 := hD.2.1 3 4 (by decide)
  have c : ((pos 1).1 < (pos 3).1 ∧ (pos 3).1 < (pos 4).1) ∨
      ((pos 1).1 < (pos 4).1 ∧ (pos 4).1 < (pos 3).1) ∨
      ((pos 3).1 < (pos 1).1 ∧ (pos 1).1 < (pos 4).1) ∨
      ((pos 3).1 < (pos 4).1 ∧ (pos 4).1 < (pos 1).1) ∨
      ((pos 4).1 < (pos 1).1 ∧ (pos 1).1 < (pos 3).1) ∨
      ((pos 4).1 < (pos 3).1 ∧ (pos 3).1 < (pos 1).1) := by omega
  rcases c with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨pos, hD, rfl, a, b⟩
  · exact key ![5, 1, 2, 4, 3, 0, 6] (by decide) (by decide) rfl a b
  · exact key ![0, 3, 2, 1, 4, 6, 5] (by decide) (by decide) rfl a b
  · exact key ![6, 3, 2, 4, 1, 0, 5] (by decide) (by decide) rfl a b
  · exact key ![5, 4, 2, 1, 3, 6, 0] (by decide) (by decide) rfl a b
  · exact key ![6, 4, 2, 3, 1, 5, 0] (by decide) (by decide) rfl a b

/-- From a drawing of `B7` on the `w × h` grid we obtain a successful run of the search. -/
theorem search_of_drawing {w h : ℕ} {pos : Fin 7 → Pt} (hD : IsDrawing adj w h pos) :
    ∃ a b x, 2 * a + 1 ≤ w ∧ 2 * b + 1 ≤ h ∧ x < w ∧
      searchY w h (search w h 5) [(a, b)] x = true := by
  obtain ⟨p1, hD1, hx1, hy1⟩ := wlog_hub hD
  obtain ⟨p, hDp, h2, h13, h34⟩ := wlog_order hD1
  rw [← h2] at hx1 hy1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hDp
  let X : Fin 7 → ℕ := fun v => (p v).1.toNat
  let Y : Fin 7 → ℕ := fun v => (p v).2.toNat
  have hX : ∀ v, ((X v : ℕ) : ℤ) = (p v).1 := fun v => Int.toNat_of_nonneg (g1 v).1
  have hY : ∀ v, ((Y v : ℕ) : ℤ) = (p v).2 := fun v => Int.toNat_of_nonneg (g1 v).2.2.1
  have hp : ∀ v, pt (X v) (Y v) = p v := fun v => Prod.ext (hX v) (hY v)
  refine ⟨X 2, Y 2, X 1, by have := hX 2; omega, by have := hY 2; omega,
    by have := hX 1; have := (g1 1).2.1; omega, ?_⟩
  apply search_complete w h X Y
  · intro v; have := hX v; have := (g1 v).2.1; omega
  · intro v; have := hY v; have := (g1 v).2.2.2; omega
  · intro u v huv; apply neq_true; have := g2 u v huv; have := hX u; have := hX v; omega
  · intro u v huv; apply neq_true; have := g3 u v huv; have := hY u; have := hY v; omega
  · intro u v t e n1 n2
    rw [← Bool.not_eq_true]
    intro hc
    have := onN_sound hc
    rw [hp, hp, hp] at this
    exact g4 u v t e n1 n2 this
  · intro a b c d e f n1 n2 n3 n4
    rw [← Bool.not_eq_true]
    intro hc
    have := crossN_sound hc
    rw [hp, hp, hp, hp] at this
    exact g5 a b c d e f n1 n2 n3 n4 this
  · rw [Nat.blt_eq]; have := hX 1; have := hX 3; omega
  · rw [Nat.blt_eq]; have := hX 3; have := hX 4; omega


/-! ### The kernel computation for the 7 x 8 grid

Hub at `(a,b)` with `a, b ≤ 3`, vertex 1 at `(x,y)`: 16 · 56 = 896 cases `p78_a_b_x_y`, each
evaluated by the kernel, then collected by column (`c78_a_b_x`) and in `c78`. -/

set_option Elab.async false

lemma searchY8 (w : ℕ) (rest : List (ℕ × ℕ) → Bool) (acc : List (ℕ × ℕ)) (x : ℕ)
    (h0 : (chk w 8 acc x 0 && rest ((x, 0) :: acc)) = false)
    (h1 : (chk w 8 acc x 1 && rest ((x, 1) :: acc)) = false)
    (h2 : (chk w 8 acc x 2 && rest ((x, 2) :: acc)) = false)
    (h3 : (chk w 8 acc x 3 && rest ((x, 3) :: acc)) = false)
    (h4 : (chk w 8 acc x 4 && rest ((x, 4) :: acc)) = false)
    (h5 : (chk w 8 acc x 5 && rest ((x, 5) :: acc)) = false)
    (h6 : (chk w 8 acc x 6 && rest ((x, 6) :: acc)) = false)
    (h7 : (chk w 8 acc x 7 && rest ((x, 7) :: acc)) = false) :
    searchY w 8 rest acc x = false := by
  unfold searchY
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.any_cons, List.any_nil, h0, h1, h2, h3, h4, h5, h6, h7, Bool.or_false]

theorem p78_0_0_0_0 : (chk 7 8 [(0, 0)] 0 0 && search 7 8 5 [(0, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_1 : (chk 7 8 [(0, 0)] 0 1 && search 7 8 5 [(0, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_2 : (chk 7 8 [(0, 0)] 0 2 && search 7 8 5 [(0, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_3 : (chk 7 8 [(0, 0)] 0 3 && search 7 8 5 [(0, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_4 : (chk 7 8 [(0, 0)] 0 4 && search 7 8 5 [(0, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_5 : (chk 7 8 [(0, 0)] 0 5 && search 7 8 5 [(0, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_6 : (chk 7 8 [(0, 0)] 0 6 && search 7 8 5 [(0, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_0_7 : (chk 7 8 [(0, 0)] 0 7 && search 7 8 5 [(0, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_0 : searchY 7 8 (search 7 8 5) [(0, 0)] 0 = false :=
  searchY8 7 _ _ _ p78_0_0_0_0 p78_0_0_0_1 p78_0_0_0_2 p78_0_0_0_3 p78_0_0_0_4 p78_0_0_0_5 p78_0_0_0_6 p78_0_0_0_7
theorem p78_0_0_1_0 : (chk 7 8 [(0, 0)] 1 0 && search 7 8 5 [(1, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_1 : (chk 7 8 [(0, 0)] 1 1 && search 7 8 5 [(1, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_2 : (chk 7 8 [(0, 0)] 1 2 && search 7 8 5 [(1, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_3 : (chk 7 8 [(0, 0)] 1 3 && search 7 8 5 [(1, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_4 : (chk 7 8 [(0, 0)] 1 4 && search 7 8 5 [(1, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_5 : (chk 7 8 [(0, 0)] 1 5 && search 7 8 5 [(1, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_6 : (chk 7 8 [(0, 0)] 1 6 && search 7 8 5 [(1, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_1_7 : (chk 7 8 [(0, 0)] 1 7 && search 7 8 5 [(1, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_1 : searchY 7 8 (search 7 8 5) [(0, 0)] 1 = false :=
  searchY8 7 _ _ _ p78_0_0_1_0 p78_0_0_1_1 p78_0_0_1_2 p78_0_0_1_3 p78_0_0_1_4 p78_0_0_1_5 p78_0_0_1_6 p78_0_0_1_7
theorem p78_0_0_2_0 : (chk 7 8 [(0, 0)] 2 0 && search 7 8 5 [(2, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_1 : (chk 7 8 [(0, 0)] 2 1 && search 7 8 5 [(2, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_2 : (chk 7 8 [(0, 0)] 2 2 && search 7 8 5 [(2, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_3 : (chk 7 8 [(0, 0)] 2 3 && search 7 8 5 [(2, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_4 : (chk 7 8 [(0, 0)] 2 4 && search 7 8 5 [(2, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_5 : (chk 7 8 [(0, 0)] 2 5 && search 7 8 5 [(2, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_6 : (chk 7 8 [(0, 0)] 2 6 && search 7 8 5 [(2, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_2_7 : (chk 7 8 [(0, 0)] 2 7 && search 7 8 5 [(2, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_2 : searchY 7 8 (search 7 8 5) [(0, 0)] 2 = false :=
  searchY8 7 _ _ _ p78_0_0_2_0 p78_0_0_2_1 p78_0_0_2_2 p78_0_0_2_3 p78_0_0_2_4 p78_0_0_2_5 p78_0_0_2_6 p78_0_0_2_7
theorem p78_0_0_3_0 : (chk 7 8 [(0, 0)] 3 0 && search 7 8 5 [(3, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_1 : (chk 7 8 [(0, 0)] 3 1 && search 7 8 5 [(3, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_2 : (chk 7 8 [(0, 0)] 3 2 && search 7 8 5 [(3, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_3 : (chk 7 8 [(0, 0)] 3 3 && search 7 8 5 [(3, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_4 : (chk 7 8 [(0, 0)] 3 4 && search 7 8 5 [(3, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_5 : (chk 7 8 [(0, 0)] 3 5 && search 7 8 5 [(3, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_6 : (chk 7 8 [(0, 0)] 3 6 && search 7 8 5 [(3, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_3_7 : (chk 7 8 [(0, 0)] 3 7 && search 7 8 5 [(3, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_3 : searchY 7 8 (search 7 8 5) [(0, 0)] 3 = false :=
  searchY8 7 _ _ _ p78_0_0_3_0 p78_0_0_3_1 p78_0_0_3_2 p78_0_0_3_3 p78_0_0_3_4 p78_0_0_3_5 p78_0_0_3_6 p78_0_0_3_7
theorem p78_0_0_4_0 : (chk 7 8 [(0, 0)] 4 0 && search 7 8 5 [(4, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_1 : (chk 7 8 [(0, 0)] 4 1 && search 7 8 5 [(4, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_2 : (chk 7 8 [(0, 0)] 4 2 && search 7 8 5 [(4, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_3 : (chk 7 8 [(0, 0)] 4 3 && search 7 8 5 [(4, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_4 : (chk 7 8 [(0, 0)] 4 4 && search 7 8 5 [(4, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_5 : (chk 7 8 [(0, 0)] 4 5 && search 7 8 5 [(4, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_6 : (chk 7 8 [(0, 0)] 4 6 && search 7 8 5 [(4, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_4_7 : (chk 7 8 [(0, 0)] 4 7 && search 7 8 5 [(4, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_4 : searchY 7 8 (search 7 8 5) [(0, 0)] 4 = false :=
  searchY8 7 _ _ _ p78_0_0_4_0 p78_0_0_4_1 p78_0_0_4_2 p78_0_0_4_3 p78_0_0_4_4 p78_0_0_4_5 p78_0_0_4_6 p78_0_0_4_7
theorem p78_0_0_5_0 : (chk 7 8 [(0, 0)] 5 0 && search 7 8 5 [(5, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_1 : (chk 7 8 [(0, 0)] 5 1 && search 7 8 5 [(5, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_2 : (chk 7 8 [(0, 0)] 5 2 && search 7 8 5 [(5, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_3 : (chk 7 8 [(0, 0)] 5 3 && search 7 8 5 [(5, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_4 : (chk 7 8 [(0, 0)] 5 4 && search 7 8 5 [(5, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_5 : (chk 7 8 [(0, 0)] 5 5 && search 7 8 5 [(5, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_6 : (chk 7 8 [(0, 0)] 5 6 && search 7 8 5 [(5, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_5_7 : (chk 7 8 [(0, 0)] 5 7 && search 7 8 5 [(5, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_5 : searchY 7 8 (search 7 8 5) [(0, 0)] 5 = false :=
  searchY8 7 _ _ _ p78_0_0_5_0 p78_0_0_5_1 p78_0_0_5_2 p78_0_0_5_3 p78_0_0_5_4 p78_0_0_5_5 p78_0_0_5_6 p78_0_0_5_7
theorem p78_0_0_6_0 : (chk 7 8 [(0, 0)] 6 0 && search 7 8 5 [(6, 0), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_1 : (chk 7 8 [(0, 0)] 6 1 && search 7 8 5 [(6, 1), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_2 : (chk 7 8 [(0, 0)] 6 2 && search 7 8 5 [(6, 2), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_3 : (chk 7 8 [(0, 0)] 6 3 && search 7 8 5 [(6, 3), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_4 : (chk 7 8 [(0, 0)] 6 4 && search 7 8 5 [(6, 4), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_5 : (chk 7 8 [(0, 0)] 6 5 && search 7 8 5 [(6, 5), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_6 : (chk 7 8 [(0, 0)] 6 6 && search 7 8 5 [(6, 6), (0, 0)]) = false := by decide +kernel
theorem p78_0_0_6_7 : (chk 7 8 [(0, 0)] 6 7 && search 7 8 5 [(6, 7), (0, 0)]) = false := by decide +kernel
theorem c78_0_0_6 : searchY 7 8 (search 7 8 5) [(0, 0)] 6 = false :=
  searchY8 7 _ _ _ p78_0_0_6_0 p78_0_0_6_1 p78_0_0_6_2 p78_0_0_6_3 p78_0_0_6_4 p78_0_0_6_5 p78_0_0_6_6 p78_0_0_6_7
theorem p78_0_1_0_0 : (chk 7 8 [(0, 1)] 0 0 && search 7 8 5 [(0, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_1 : (chk 7 8 [(0, 1)] 0 1 && search 7 8 5 [(0, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_2 : (chk 7 8 [(0, 1)] 0 2 && search 7 8 5 [(0, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_3 : (chk 7 8 [(0, 1)] 0 3 && search 7 8 5 [(0, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_4 : (chk 7 8 [(0, 1)] 0 4 && search 7 8 5 [(0, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_5 : (chk 7 8 [(0, 1)] 0 5 && search 7 8 5 [(0, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_6 : (chk 7 8 [(0, 1)] 0 6 && search 7 8 5 [(0, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_0_7 : (chk 7 8 [(0, 1)] 0 7 && search 7 8 5 [(0, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_0 : searchY 7 8 (search 7 8 5) [(0, 1)] 0 = false :=
  searchY8 7 _ _ _ p78_0_1_0_0 p78_0_1_0_1 p78_0_1_0_2 p78_0_1_0_3 p78_0_1_0_4 p78_0_1_0_5 p78_0_1_0_6 p78_0_1_0_7
theorem p78_0_1_1_0 : (chk 7 8 [(0, 1)] 1 0 && search 7 8 5 [(1, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_1 : (chk 7 8 [(0, 1)] 1 1 && search 7 8 5 [(1, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_2 : (chk 7 8 [(0, 1)] 1 2 && search 7 8 5 [(1, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_3 : (chk 7 8 [(0, 1)] 1 3 && search 7 8 5 [(1, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_4 : (chk 7 8 [(0, 1)] 1 4 && search 7 8 5 [(1, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_5 : (chk 7 8 [(0, 1)] 1 5 && search 7 8 5 [(1, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_6 : (chk 7 8 [(0, 1)] 1 6 && search 7 8 5 [(1, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_1_7 : (chk 7 8 [(0, 1)] 1 7 && search 7 8 5 [(1, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_1 : searchY 7 8 (search 7 8 5) [(0, 1)] 1 = false :=
  searchY8 7 _ _ _ p78_0_1_1_0 p78_0_1_1_1 p78_0_1_1_2 p78_0_1_1_3 p78_0_1_1_4 p78_0_1_1_5 p78_0_1_1_6 p78_0_1_1_7
theorem p78_0_1_2_0 : (chk 7 8 [(0, 1)] 2 0 && search 7 8 5 [(2, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_1 : (chk 7 8 [(0, 1)] 2 1 && search 7 8 5 [(2, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_2 : (chk 7 8 [(0, 1)] 2 2 && search 7 8 5 [(2, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_3 : (chk 7 8 [(0, 1)] 2 3 && search 7 8 5 [(2, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_4 : (chk 7 8 [(0, 1)] 2 4 && search 7 8 5 [(2, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_5 : (chk 7 8 [(0, 1)] 2 5 && search 7 8 5 [(2, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_6 : (chk 7 8 [(0, 1)] 2 6 && search 7 8 5 [(2, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_2_7 : (chk 7 8 [(0, 1)] 2 7 && search 7 8 5 [(2, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_2 : searchY 7 8 (search 7 8 5) [(0, 1)] 2 = false :=
  searchY8 7 _ _ _ p78_0_1_2_0 p78_0_1_2_1 p78_0_1_2_2 p78_0_1_2_3 p78_0_1_2_4 p78_0_1_2_5 p78_0_1_2_6 p78_0_1_2_7
theorem p78_0_1_3_0 : (chk 7 8 [(0, 1)] 3 0 && search 7 8 5 [(3, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_1 : (chk 7 8 [(0, 1)] 3 1 && search 7 8 5 [(3, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_2 : (chk 7 8 [(0, 1)] 3 2 && search 7 8 5 [(3, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_3 : (chk 7 8 [(0, 1)] 3 3 && search 7 8 5 [(3, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_4 : (chk 7 8 [(0, 1)] 3 4 && search 7 8 5 [(3, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_5 : (chk 7 8 [(0, 1)] 3 5 && search 7 8 5 [(3, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_6 : (chk 7 8 [(0, 1)] 3 6 && search 7 8 5 [(3, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_3_7 : (chk 7 8 [(0, 1)] 3 7 && search 7 8 5 [(3, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_3 : searchY 7 8 (search 7 8 5) [(0, 1)] 3 = false :=
  searchY8 7 _ _ _ p78_0_1_3_0 p78_0_1_3_1 p78_0_1_3_2 p78_0_1_3_3 p78_0_1_3_4 p78_0_1_3_5 p78_0_1_3_6 p78_0_1_3_7
theorem p78_0_1_4_0 : (chk 7 8 [(0, 1)] 4 0 && search 7 8 5 [(4, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_1 : (chk 7 8 [(0, 1)] 4 1 && search 7 8 5 [(4, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_2 : (chk 7 8 [(0, 1)] 4 2 && search 7 8 5 [(4, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_3 : (chk 7 8 [(0, 1)] 4 3 && search 7 8 5 [(4, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_4 : (chk 7 8 [(0, 1)] 4 4 && search 7 8 5 [(4, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_5 : (chk 7 8 [(0, 1)] 4 5 && search 7 8 5 [(4, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_6 : (chk 7 8 [(0, 1)] 4 6 && search 7 8 5 [(4, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_4_7 : (chk 7 8 [(0, 1)] 4 7 && search 7 8 5 [(4, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_4 : searchY 7 8 (search 7 8 5) [(0, 1)] 4 = false :=
  searchY8 7 _ _ _ p78_0_1_4_0 p78_0_1_4_1 p78_0_1_4_2 p78_0_1_4_3 p78_0_1_4_4 p78_0_1_4_5 p78_0_1_4_6 p78_0_1_4_7
theorem p78_0_1_5_0 : (chk 7 8 [(0, 1)] 5 0 && search 7 8 5 [(5, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_1 : (chk 7 8 [(0, 1)] 5 1 && search 7 8 5 [(5, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_2 : (chk 7 8 [(0, 1)] 5 2 && search 7 8 5 [(5, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_3 : (chk 7 8 [(0, 1)] 5 3 && search 7 8 5 [(5, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_4 : (chk 7 8 [(0, 1)] 5 4 && search 7 8 5 [(5, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_5 : (chk 7 8 [(0, 1)] 5 5 && search 7 8 5 [(5, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_6 : (chk 7 8 [(0, 1)] 5 6 && search 7 8 5 [(5, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_5_7 : (chk 7 8 [(0, 1)] 5 7 && search 7 8 5 [(5, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_5 : searchY 7 8 (search 7 8 5) [(0, 1)] 5 = false :=
  searchY8 7 _ _ _ p78_0_1_5_0 p78_0_1_5_1 p78_0_1_5_2 p78_0_1_5_3 p78_0_1_5_4 p78_0_1_5_5 p78_0_1_5_6 p78_0_1_5_7
theorem p78_0_1_6_0 : (chk 7 8 [(0, 1)] 6 0 && search 7 8 5 [(6, 0), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_1 : (chk 7 8 [(0, 1)] 6 1 && search 7 8 5 [(6, 1), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_2 : (chk 7 8 [(0, 1)] 6 2 && search 7 8 5 [(6, 2), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_3 : (chk 7 8 [(0, 1)] 6 3 && search 7 8 5 [(6, 3), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_4 : (chk 7 8 [(0, 1)] 6 4 && search 7 8 5 [(6, 4), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_5 : (chk 7 8 [(0, 1)] 6 5 && search 7 8 5 [(6, 5), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_6 : (chk 7 8 [(0, 1)] 6 6 && search 7 8 5 [(6, 6), (0, 1)]) = false := by decide +kernel
theorem p78_0_1_6_7 : (chk 7 8 [(0, 1)] 6 7 && search 7 8 5 [(6, 7), (0, 1)]) = false := by decide +kernel
theorem c78_0_1_6 : searchY 7 8 (search 7 8 5) [(0, 1)] 6 = false :=
  searchY8 7 _ _ _ p78_0_1_6_0 p78_0_1_6_1 p78_0_1_6_2 p78_0_1_6_3 p78_0_1_6_4 p78_0_1_6_5 p78_0_1_6_6 p78_0_1_6_7
theorem p78_0_2_0_0 : (chk 7 8 [(0, 2)] 0 0 && search 7 8 5 [(0, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_1 : (chk 7 8 [(0, 2)] 0 1 && search 7 8 5 [(0, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_2 : (chk 7 8 [(0, 2)] 0 2 && search 7 8 5 [(0, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_3 : (chk 7 8 [(0, 2)] 0 3 && search 7 8 5 [(0, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_4 : (chk 7 8 [(0, 2)] 0 4 && search 7 8 5 [(0, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_5 : (chk 7 8 [(0, 2)] 0 5 && search 7 8 5 [(0, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_6 : (chk 7 8 [(0, 2)] 0 6 && search 7 8 5 [(0, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_0_7 : (chk 7 8 [(0, 2)] 0 7 && search 7 8 5 [(0, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_0 : searchY 7 8 (search 7 8 5) [(0, 2)] 0 = false :=
  searchY8 7 _ _ _ p78_0_2_0_0 p78_0_2_0_1 p78_0_2_0_2 p78_0_2_0_3 p78_0_2_0_4 p78_0_2_0_5 p78_0_2_0_6 p78_0_2_0_7
theorem p78_0_2_1_0 : (chk 7 8 [(0, 2)] 1 0 && search 7 8 5 [(1, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_1 : (chk 7 8 [(0, 2)] 1 1 && search 7 8 5 [(1, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_2 : (chk 7 8 [(0, 2)] 1 2 && search 7 8 5 [(1, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_3 : (chk 7 8 [(0, 2)] 1 3 && search 7 8 5 [(1, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_4 : (chk 7 8 [(0, 2)] 1 4 && search 7 8 5 [(1, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_5 : (chk 7 8 [(0, 2)] 1 5 && search 7 8 5 [(1, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_6 : (chk 7 8 [(0, 2)] 1 6 && search 7 8 5 [(1, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_1_7 : (chk 7 8 [(0, 2)] 1 7 && search 7 8 5 [(1, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_1 : searchY 7 8 (search 7 8 5) [(0, 2)] 1 = false :=
  searchY8 7 _ _ _ p78_0_2_1_0 p78_0_2_1_1 p78_0_2_1_2 p78_0_2_1_3 p78_0_2_1_4 p78_0_2_1_5 p78_0_2_1_6 p78_0_2_1_7
theorem p78_0_2_2_0 : (chk 7 8 [(0, 2)] 2 0 && search 7 8 5 [(2, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_1 : (chk 7 8 [(0, 2)] 2 1 && search 7 8 5 [(2, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_2 : (chk 7 8 [(0, 2)] 2 2 && search 7 8 5 [(2, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_3 : (chk 7 8 [(0, 2)] 2 3 && search 7 8 5 [(2, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_4 : (chk 7 8 [(0, 2)] 2 4 && search 7 8 5 [(2, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_5 : (chk 7 8 [(0, 2)] 2 5 && search 7 8 5 [(2, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_6 : (chk 7 8 [(0, 2)] 2 6 && search 7 8 5 [(2, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_2_7 : (chk 7 8 [(0, 2)] 2 7 && search 7 8 5 [(2, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_2 : searchY 7 8 (search 7 8 5) [(0, 2)] 2 = false :=
  searchY8 7 _ _ _ p78_0_2_2_0 p78_0_2_2_1 p78_0_2_2_2 p78_0_2_2_3 p78_0_2_2_4 p78_0_2_2_5 p78_0_2_2_6 p78_0_2_2_7
theorem p78_0_2_3_0 : (chk 7 8 [(0, 2)] 3 0 && search 7 8 5 [(3, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_1 : (chk 7 8 [(0, 2)] 3 1 && search 7 8 5 [(3, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_2 : (chk 7 8 [(0, 2)] 3 2 && search 7 8 5 [(3, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_3 : (chk 7 8 [(0, 2)] 3 3 && search 7 8 5 [(3, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_4 : (chk 7 8 [(0, 2)] 3 4 && search 7 8 5 [(3, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_5 : (chk 7 8 [(0, 2)] 3 5 && search 7 8 5 [(3, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_6 : (chk 7 8 [(0, 2)] 3 6 && search 7 8 5 [(3, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_3_7 : (chk 7 8 [(0, 2)] 3 7 && search 7 8 5 [(3, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_3 : searchY 7 8 (search 7 8 5) [(0, 2)] 3 = false :=
  searchY8 7 _ _ _ p78_0_2_3_0 p78_0_2_3_1 p78_0_2_3_2 p78_0_2_3_3 p78_0_2_3_4 p78_0_2_3_5 p78_0_2_3_6 p78_0_2_3_7
theorem p78_0_2_4_0 : (chk 7 8 [(0, 2)] 4 0 && search 7 8 5 [(4, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_1 : (chk 7 8 [(0, 2)] 4 1 && search 7 8 5 [(4, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_2 : (chk 7 8 [(0, 2)] 4 2 && search 7 8 5 [(4, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_3 : (chk 7 8 [(0, 2)] 4 3 && search 7 8 5 [(4, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_4 : (chk 7 8 [(0, 2)] 4 4 && search 7 8 5 [(4, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_5 : (chk 7 8 [(0, 2)] 4 5 && search 7 8 5 [(4, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_6 : (chk 7 8 [(0, 2)] 4 6 && search 7 8 5 [(4, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_4_7 : (chk 7 8 [(0, 2)] 4 7 && search 7 8 5 [(4, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_4 : searchY 7 8 (search 7 8 5) [(0, 2)] 4 = false :=
  searchY8 7 _ _ _ p78_0_2_4_0 p78_0_2_4_1 p78_0_2_4_2 p78_0_2_4_3 p78_0_2_4_4 p78_0_2_4_5 p78_0_2_4_6 p78_0_2_4_7
theorem p78_0_2_5_0 : (chk 7 8 [(0, 2)] 5 0 && search 7 8 5 [(5, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_1 : (chk 7 8 [(0, 2)] 5 1 && search 7 8 5 [(5, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_2 : (chk 7 8 [(0, 2)] 5 2 && search 7 8 5 [(5, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_3 : (chk 7 8 [(0, 2)] 5 3 && search 7 8 5 [(5, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_4 : (chk 7 8 [(0, 2)] 5 4 && search 7 8 5 [(5, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_5 : (chk 7 8 [(0, 2)] 5 5 && search 7 8 5 [(5, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_6 : (chk 7 8 [(0, 2)] 5 6 && search 7 8 5 [(5, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_5_7 : (chk 7 8 [(0, 2)] 5 7 && search 7 8 5 [(5, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_5 : searchY 7 8 (search 7 8 5) [(0, 2)] 5 = false :=
  searchY8 7 _ _ _ p78_0_2_5_0 p78_0_2_5_1 p78_0_2_5_2 p78_0_2_5_3 p78_0_2_5_4 p78_0_2_5_5 p78_0_2_5_6 p78_0_2_5_7
theorem p78_0_2_6_0 : (chk 7 8 [(0, 2)] 6 0 && search 7 8 5 [(6, 0), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_1 : (chk 7 8 [(0, 2)] 6 1 && search 7 8 5 [(6, 1), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_2 : (chk 7 8 [(0, 2)] 6 2 && search 7 8 5 [(6, 2), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_3 : (chk 7 8 [(0, 2)] 6 3 && search 7 8 5 [(6, 3), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_4 : (chk 7 8 [(0, 2)] 6 4 && search 7 8 5 [(6, 4), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_5 : (chk 7 8 [(0, 2)] 6 5 && search 7 8 5 [(6, 5), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_6 : (chk 7 8 [(0, 2)] 6 6 && search 7 8 5 [(6, 6), (0, 2)]) = false := by decide +kernel
theorem p78_0_2_6_7 : (chk 7 8 [(0, 2)] 6 7 && search 7 8 5 [(6, 7), (0, 2)]) = false := by decide +kernel
theorem c78_0_2_6 : searchY 7 8 (search 7 8 5) [(0, 2)] 6 = false :=
  searchY8 7 _ _ _ p78_0_2_6_0 p78_0_2_6_1 p78_0_2_6_2 p78_0_2_6_3 p78_0_2_6_4 p78_0_2_6_5 p78_0_2_6_6 p78_0_2_6_7
theorem p78_0_3_0_0 : (chk 7 8 [(0, 3)] 0 0 && search 7 8 5 [(0, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_1 : (chk 7 8 [(0, 3)] 0 1 && search 7 8 5 [(0, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_2 : (chk 7 8 [(0, 3)] 0 2 && search 7 8 5 [(0, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_3 : (chk 7 8 [(0, 3)] 0 3 && search 7 8 5 [(0, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_4 : (chk 7 8 [(0, 3)] 0 4 && search 7 8 5 [(0, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_5 : (chk 7 8 [(0, 3)] 0 5 && search 7 8 5 [(0, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_6 : (chk 7 8 [(0, 3)] 0 6 && search 7 8 5 [(0, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_0_7 : (chk 7 8 [(0, 3)] 0 7 && search 7 8 5 [(0, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_0 : searchY 7 8 (search 7 8 5) [(0, 3)] 0 = false :=
  searchY8 7 _ _ _ p78_0_3_0_0 p78_0_3_0_1 p78_0_3_0_2 p78_0_3_0_3 p78_0_3_0_4 p78_0_3_0_5 p78_0_3_0_6 p78_0_3_0_7
theorem p78_0_3_1_0 : (chk 7 8 [(0, 3)] 1 0 && search 7 8 5 [(1, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_1 : (chk 7 8 [(0, 3)] 1 1 && search 7 8 5 [(1, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_2 : (chk 7 8 [(0, 3)] 1 2 && search 7 8 5 [(1, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_3 : (chk 7 8 [(0, 3)] 1 3 && search 7 8 5 [(1, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_4 : (chk 7 8 [(0, 3)] 1 4 && search 7 8 5 [(1, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_5 : (chk 7 8 [(0, 3)] 1 5 && search 7 8 5 [(1, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_6 : (chk 7 8 [(0, 3)] 1 6 && search 7 8 5 [(1, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_1_7 : (chk 7 8 [(0, 3)] 1 7 && search 7 8 5 [(1, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_1 : searchY 7 8 (search 7 8 5) [(0, 3)] 1 = false :=
  searchY8 7 _ _ _ p78_0_3_1_0 p78_0_3_1_1 p78_0_3_1_2 p78_0_3_1_3 p78_0_3_1_4 p78_0_3_1_5 p78_0_3_1_6 p78_0_3_1_7
theorem p78_0_3_2_0 : (chk 7 8 [(0, 3)] 2 0 && search 7 8 5 [(2, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_1 : (chk 7 8 [(0, 3)] 2 1 && search 7 8 5 [(2, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_2 : (chk 7 8 [(0, 3)] 2 2 && search 7 8 5 [(2, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_3 : (chk 7 8 [(0, 3)] 2 3 && search 7 8 5 [(2, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_4 : (chk 7 8 [(0, 3)] 2 4 && search 7 8 5 [(2, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_5 : (chk 7 8 [(0, 3)] 2 5 && search 7 8 5 [(2, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_6 : (chk 7 8 [(0, 3)] 2 6 && search 7 8 5 [(2, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_2_7 : (chk 7 8 [(0, 3)] 2 7 && search 7 8 5 [(2, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_2 : searchY 7 8 (search 7 8 5) [(0, 3)] 2 = false :=
  searchY8 7 _ _ _ p78_0_3_2_0 p78_0_3_2_1 p78_0_3_2_2 p78_0_3_2_3 p78_0_3_2_4 p78_0_3_2_5 p78_0_3_2_6 p78_0_3_2_7
theorem p78_0_3_3_0 : (chk 7 8 [(0, 3)] 3 0 && search 7 8 5 [(3, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_1 : (chk 7 8 [(0, 3)] 3 1 && search 7 8 5 [(3, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_2 : (chk 7 8 [(0, 3)] 3 2 && search 7 8 5 [(3, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_3 : (chk 7 8 [(0, 3)] 3 3 && search 7 8 5 [(3, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_4 : (chk 7 8 [(0, 3)] 3 4 && search 7 8 5 [(3, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_5 : (chk 7 8 [(0, 3)] 3 5 && search 7 8 5 [(3, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_6 : (chk 7 8 [(0, 3)] 3 6 && search 7 8 5 [(3, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_3_7 : (chk 7 8 [(0, 3)] 3 7 && search 7 8 5 [(3, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_3 : searchY 7 8 (search 7 8 5) [(0, 3)] 3 = false :=
  searchY8 7 _ _ _ p78_0_3_3_0 p78_0_3_3_1 p78_0_3_3_2 p78_0_3_3_3 p78_0_3_3_4 p78_0_3_3_5 p78_0_3_3_6 p78_0_3_3_7
theorem p78_0_3_4_0 : (chk 7 8 [(0, 3)] 4 0 && search 7 8 5 [(4, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_1 : (chk 7 8 [(0, 3)] 4 1 && search 7 8 5 [(4, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_2 : (chk 7 8 [(0, 3)] 4 2 && search 7 8 5 [(4, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_3 : (chk 7 8 [(0, 3)] 4 3 && search 7 8 5 [(4, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_4 : (chk 7 8 [(0, 3)] 4 4 && search 7 8 5 [(4, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_5 : (chk 7 8 [(0, 3)] 4 5 && search 7 8 5 [(4, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_6 : (chk 7 8 [(0, 3)] 4 6 && search 7 8 5 [(4, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_4_7 : (chk 7 8 [(0, 3)] 4 7 && search 7 8 5 [(4, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_4 : searchY 7 8 (search 7 8 5) [(0, 3)] 4 = false :=
  searchY8 7 _ _ _ p78_0_3_4_0 p78_0_3_4_1 p78_0_3_4_2 p78_0_3_4_3 p78_0_3_4_4 p78_0_3_4_5 p78_0_3_4_6 p78_0_3_4_7
theorem p78_0_3_5_0 : (chk 7 8 [(0, 3)] 5 0 && search 7 8 5 [(5, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_1 : (chk 7 8 [(0, 3)] 5 1 && search 7 8 5 [(5, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_2 : (chk 7 8 [(0, 3)] 5 2 && search 7 8 5 [(5, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_3 : (chk 7 8 [(0, 3)] 5 3 && search 7 8 5 [(5, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_4 : (chk 7 8 [(0, 3)] 5 4 && search 7 8 5 [(5, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_5 : (chk 7 8 [(0, 3)] 5 5 && search 7 8 5 [(5, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_6 : (chk 7 8 [(0, 3)] 5 6 && search 7 8 5 [(5, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_5_7 : (chk 7 8 [(0, 3)] 5 7 && search 7 8 5 [(5, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_5 : searchY 7 8 (search 7 8 5) [(0, 3)] 5 = false :=
  searchY8 7 _ _ _ p78_0_3_5_0 p78_0_3_5_1 p78_0_3_5_2 p78_0_3_5_3 p78_0_3_5_4 p78_0_3_5_5 p78_0_3_5_6 p78_0_3_5_7
theorem p78_0_3_6_0 : (chk 7 8 [(0, 3)] 6 0 && search 7 8 5 [(6, 0), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_1 : (chk 7 8 [(0, 3)] 6 1 && search 7 8 5 [(6, 1), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_2 : (chk 7 8 [(0, 3)] 6 2 && search 7 8 5 [(6, 2), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_3 : (chk 7 8 [(0, 3)] 6 3 && search 7 8 5 [(6, 3), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_4 : (chk 7 8 [(0, 3)] 6 4 && search 7 8 5 [(6, 4), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_5 : (chk 7 8 [(0, 3)] 6 5 && search 7 8 5 [(6, 5), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_6 : (chk 7 8 [(0, 3)] 6 6 && search 7 8 5 [(6, 6), (0, 3)]) = false := by decide +kernel
theorem p78_0_3_6_7 : (chk 7 8 [(0, 3)] 6 7 && search 7 8 5 [(6, 7), (0, 3)]) = false := by decide +kernel
theorem c78_0_3_6 : searchY 7 8 (search 7 8 5) [(0, 3)] 6 = false :=
  searchY8 7 _ _ _ p78_0_3_6_0 p78_0_3_6_1 p78_0_3_6_2 p78_0_3_6_3 p78_0_3_6_4 p78_0_3_6_5 p78_0_3_6_6 p78_0_3_6_7
theorem p78_1_0_0_0 : (chk 7 8 [(1, 0)] 0 0 && search 7 8 5 [(0, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_1 : (chk 7 8 [(1, 0)] 0 1 && search 7 8 5 [(0, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_2 : (chk 7 8 [(1, 0)] 0 2 && search 7 8 5 [(0, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_3 : (chk 7 8 [(1, 0)] 0 3 && search 7 8 5 [(0, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_4 : (chk 7 8 [(1, 0)] 0 4 && search 7 8 5 [(0, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_5 : (chk 7 8 [(1, 0)] 0 5 && search 7 8 5 [(0, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_6 : (chk 7 8 [(1, 0)] 0 6 && search 7 8 5 [(0, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_0_7 : (chk 7 8 [(1, 0)] 0 7 && search 7 8 5 [(0, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_0 : searchY 7 8 (search 7 8 5) [(1, 0)] 0 = false :=
  searchY8 7 _ _ _ p78_1_0_0_0 p78_1_0_0_1 p78_1_0_0_2 p78_1_0_0_3 p78_1_0_0_4 p78_1_0_0_5 p78_1_0_0_6 p78_1_0_0_7
theorem p78_1_0_1_0 : (chk 7 8 [(1, 0)] 1 0 && search 7 8 5 [(1, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_1 : (chk 7 8 [(1, 0)] 1 1 && search 7 8 5 [(1, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_2 : (chk 7 8 [(1, 0)] 1 2 && search 7 8 5 [(1, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_3 : (chk 7 8 [(1, 0)] 1 3 && search 7 8 5 [(1, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_4 : (chk 7 8 [(1, 0)] 1 4 && search 7 8 5 [(1, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_5 : (chk 7 8 [(1, 0)] 1 5 && search 7 8 5 [(1, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_6 : (chk 7 8 [(1, 0)] 1 6 && search 7 8 5 [(1, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_1_7 : (chk 7 8 [(1, 0)] 1 7 && search 7 8 5 [(1, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_1 : searchY 7 8 (search 7 8 5) [(1, 0)] 1 = false :=
  searchY8 7 _ _ _ p78_1_0_1_0 p78_1_0_1_1 p78_1_0_1_2 p78_1_0_1_3 p78_1_0_1_4 p78_1_0_1_5 p78_1_0_1_6 p78_1_0_1_7
theorem p78_1_0_2_0 : (chk 7 8 [(1, 0)] 2 0 && search 7 8 5 [(2, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_1 : (chk 7 8 [(1, 0)] 2 1 && search 7 8 5 [(2, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_2 : (chk 7 8 [(1, 0)] 2 2 && search 7 8 5 [(2, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_3 : (chk 7 8 [(1, 0)] 2 3 && search 7 8 5 [(2, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_4 : (chk 7 8 [(1, 0)] 2 4 && search 7 8 5 [(2, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_5 : (chk 7 8 [(1, 0)] 2 5 && search 7 8 5 [(2, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_6 : (chk 7 8 [(1, 0)] 2 6 && search 7 8 5 [(2, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_2_7 : (chk 7 8 [(1, 0)] 2 7 && search 7 8 5 [(2, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_2 : searchY 7 8 (search 7 8 5) [(1, 0)] 2 = false :=
  searchY8 7 _ _ _ p78_1_0_2_0 p78_1_0_2_1 p78_1_0_2_2 p78_1_0_2_3 p78_1_0_2_4 p78_1_0_2_5 p78_1_0_2_6 p78_1_0_2_7
theorem p78_1_0_3_0 : (chk 7 8 [(1, 0)] 3 0 && search 7 8 5 [(3, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_1 : (chk 7 8 [(1, 0)] 3 1 && search 7 8 5 [(3, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_2 : (chk 7 8 [(1, 0)] 3 2 && search 7 8 5 [(3, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_3 : (chk 7 8 [(1, 0)] 3 3 && search 7 8 5 [(3, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_4 : (chk 7 8 [(1, 0)] 3 4 && search 7 8 5 [(3, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_5 : (chk 7 8 [(1, 0)] 3 5 && search 7 8 5 [(3, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_6 : (chk 7 8 [(1, 0)] 3 6 && search 7 8 5 [(3, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_3_7 : (chk 7 8 [(1, 0)] 3 7 && search 7 8 5 [(3, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_3 : searchY 7 8 (search 7 8 5) [(1, 0)] 3 = false :=
  searchY8 7 _ _ _ p78_1_0_3_0 p78_1_0_3_1 p78_1_0_3_2 p78_1_0_3_3 p78_1_0_3_4 p78_1_0_3_5 p78_1_0_3_6 p78_1_0_3_7
theorem p78_1_0_4_0 : (chk 7 8 [(1, 0)] 4 0 && search 7 8 5 [(4, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_1 : (chk 7 8 [(1, 0)] 4 1 && search 7 8 5 [(4, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_2 : (chk 7 8 [(1, 0)] 4 2 && search 7 8 5 [(4, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_3 : (chk 7 8 [(1, 0)] 4 3 && search 7 8 5 [(4, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_4 : (chk 7 8 [(1, 0)] 4 4 && search 7 8 5 [(4, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_5 : (chk 7 8 [(1, 0)] 4 5 && search 7 8 5 [(4, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_6 : (chk 7 8 [(1, 0)] 4 6 && search 7 8 5 [(4, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_4_7 : (chk 7 8 [(1, 0)] 4 7 && search 7 8 5 [(4, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_4 : searchY 7 8 (search 7 8 5) [(1, 0)] 4 = false :=
  searchY8 7 _ _ _ p78_1_0_4_0 p78_1_0_4_1 p78_1_0_4_2 p78_1_0_4_3 p78_1_0_4_4 p78_1_0_4_5 p78_1_0_4_6 p78_1_0_4_7
theorem p78_1_0_5_0 : (chk 7 8 [(1, 0)] 5 0 && search 7 8 5 [(5, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_1 : (chk 7 8 [(1, 0)] 5 1 && search 7 8 5 [(5, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_2 : (chk 7 8 [(1, 0)] 5 2 && search 7 8 5 [(5, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_3 : (chk 7 8 [(1, 0)] 5 3 && search 7 8 5 [(5, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_4 : (chk 7 8 [(1, 0)] 5 4 && search 7 8 5 [(5, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_5 : (chk 7 8 [(1, 0)] 5 5 && search 7 8 5 [(5, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_6 : (chk 7 8 [(1, 0)] 5 6 && search 7 8 5 [(5, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_5_7 : (chk 7 8 [(1, 0)] 5 7 && search 7 8 5 [(5, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_5 : searchY 7 8 (search 7 8 5) [(1, 0)] 5 = false :=
  searchY8 7 _ _ _ p78_1_0_5_0 p78_1_0_5_1 p78_1_0_5_2 p78_1_0_5_3 p78_1_0_5_4 p78_1_0_5_5 p78_1_0_5_6 p78_1_0_5_7
theorem p78_1_0_6_0 : (chk 7 8 [(1, 0)] 6 0 && search 7 8 5 [(6, 0), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_1 : (chk 7 8 [(1, 0)] 6 1 && search 7 8 5 [(6, 1), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_2 : (chk 7 8 [(1, 0)] 6 2 && search 7 8 5 [(6, 2), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_3 : (chk 7 8 [(1, 0)] 6 3 && search 7 8 5 [(6, 3), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_4 : (chk 7 8 [(1, 0)] 6 4 && search 7 8 5 [(6, 4), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_5 : (chk 7 8 [(1, 0)] 6 5 && search 7 8 5 [(6, 5), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_6 : (chk 7 8 [(1, 0)] 6 6 && search 7 8 5 [(6, 6), (1, 0)]) = false := by decide +kernel
theorem p78_1_0_6_7 : (chk 7 8 [(1, 0)] 6 7 && search 7 8 5 [(6, 7), (1, 0)]) = false := by decide +kernel
theorem c78_1_0_6 : searchY 7 8 (search 7 8 5) [(1, 0)] 6 = false :=
  searchY8 7 _ _ _ p78_1_0_6_0 p78_1_0_6_1 p78_1_0_6_2 p78_1_0_6_3 p78_1_0_6_4 p78_1_0_6_5 p78_1_0_6_6 p78_1_0_6_7
theorem p78_1_1_0_0 : (chk 7 8 [(1, 1)] 0 0 && search 7 8 5 [(0, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_1 : (chk 7 8 [(1, 1)] 0 1 && search 7 8 5 [(0, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_2 : (chk 7 8 [(1, 1)] 0 2 && search 7 8 5 [(0, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_3 : (chk 7 8 [(1, 1)] 0 3 && search 7 8 5 [(0, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_4 : (chk 7 8 [(1, 1)] 0 4 && search 7 8 5 [(0, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_5 : (chk 7 8 [(1, 1)] 0 5 && search 7 8 5 [(0, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_6 : (chk 7 8 [(1, 1)] 0 6 && search 7 8 5 [(0, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_0_7 : (chk 7 8 [(1, 1)] 0 7 && search 7 8 5 [(0, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_0 : searchY 7 8 (search 7 8 5) [(1, 1)] 0 = false :=
  searchY8 7 _ _ _ p78_1_1_0_0 p78_1_1_0_1 p78_1_1_0_2 p78_1_1_0_3 p78_1_1_0_4 p78_1_1_0_5 p78_1_1_0_6 p78_1_1_0_7
theorem p78_1_1_1_0 : (chk 7 8 [(1, 1)] 1 0 && search 7 8 5 [(1, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_1 : (chk 7 8 [(1, 1)] 1 1 && search 7 8 5 [(1, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_2 : (chk 7 8 [(1, 1)] 1 2 && search 7 8 5 [(1, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_3 : (chk 7 8 [(1, 1)] 1 3 && search 7 8 5 [(1, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_4 : (chk 7 8 [(1, 1)] 1 4 && search 7 8 5 [(1, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_5 : (chk 7 8 [(1, 1)] 1 5 && search 7 8 5 [(1, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_6 : (chk 7 8 [(1, 1)] 1 6 && search 7 8 5 [(1, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_1_7 : (chk 7 8 [(1, 1)] 1 7 && search 7 8 5 [(1, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_1 : searchY 7 8 (search 7 8 5) [(1, 1)] 1 = false :=
  searchY8 7 _ _ _ p78_1_1_1_0 p78_1_1_1_1 p78_1_1_1_2 p78_1_1_1_3 p78_1_1_1_4 p78_1_1_1_5 p78_1_1_1_6 p78_1_1_1_7
theorem p78_1_1_2_0 : (chk 7 8 [(1, 1)] 2 0 && search 7 8 5 [(2, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_1 : (chk 7 8 [(1, 1)] 2 1 && search 7 8 5 [(2, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_2 : (chk 7 8 [(1, 1)] 2 2 && search 7 8 5 [(2, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_3 : (chk 7 8 [(1, 1)] 2 3 && search 7 8 5 [(2, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_4 : (chk 7 8 [(1, 1)] 2 4 && search 7 8 5 [(2, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_5 : (chk 7 8 [(1, 1)] 2 5 && search 7 8 5 [(2, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_6 : (chk 7 8 [(1, 1)] 2 6 && search 7 8 5 [(2, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_2_7 : (chk 7 8 [(1, 1)] 2 7 && search 7 8 5 [(2, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_2 : searchY 7 8 (search 7 8 5) [(1, 1)] 2 = false :=
  searchY8 7 _ _ _ p78_1_1_2_0 p78_1_1_2_1 p78_1_1_2_2 p78_1_1_2_3 p78_1_1_2_4 p78_1_1_2_5 p78_1_1_2_6 p78_1_1_2_7
theorem p78_1_1_3_0 : (chk 7 8 [(1, 1)] 3 0 && search 7 8 5 [(3, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_1 : (chk 7 8 [(1, 1)] 3 1 && search 7 8 5 [(3, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_2 : (chk 7 8 [(1, 1)] 3 2 && search 7 8 5 [(3, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_3 : (chk 7 8 [(1, 1)] 3 3 && search 7 8 5 [(3, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_4 : (chk 7 8 [(1, 1)] 3 4 && search 7 8 5 [(3, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_5 : (chk 7 8 [(1, 1)] 3 5 && search 7 8 5 [(3, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_6 : (chk 7 8 [(1, 1)] 3 6 && search 7 8 5 [(3, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_3_7 : (chk 7 8 [(1, 1)] 3 7 && search 7 8 5 [(3, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_3 : searchY 7 8 (search 7 8 5) [(1, 1)] 3 = false :=
  searchY8 7 _ _ _ p78_1_1_3_0 p78_1_1_3_1 p78_1_1_3_2 p78_1_1_3_3 p78_1_1_3_4 p78_1_1_3_5 p78_1_1_3_6 p78_1_1_3_7
theorem p78_1_1_4_0 : (chk 7 8 [(1, 1)] 4 0 && search 7 8 5 [(4, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_1 : (chk 7 8 [(1, 1)] 4 1 && search 7 8 5 [(4, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_2 : (chk 7 8 [(1, 1)] 4 2 && search 7 8 5 [(4, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_3 : (chk 7 8 [(1, 1)] 4 3 && search 7 8 5 [(4, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_4 : (chk 7 8 [(1, 1)] 4 4 && search 7 8 5 [(4, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_5 : (chk 7 8 [(1, 1)] 4 5 && search 7 8 5 [(4, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_6 : (chk 7 8 [(1, 1)] 4 6 && search 7 8 5 [(4, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_4_7 : (chk 7 8 [(1, 1)] 4 7 && search 7 8 5 [(4, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_4 : searchY 7 8 (search 7 8 5) [(1, 1)] 4 = false :=
  searchY8 7 _ _ _ p78_1_1_4_0 p78_1_1_4_1 p78_1_1_4_2 p78_1_1_4_3 p78_1_1_4_4 p78_1_1_4_5 p78_1_1_4_6 p78_1_1_4_7
theorem p78_1_1_5_0 : (chk 7 8 [(1, 1)] 5 0 && search 7 8 5 [(5, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_1 : (chk 7 8 [(1, 1)] 5 1 && search 7 8 5 [(5, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_2 : (chk 7 8 [(1, 1)] 5 2 && search 7 8 5 [(5, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_3 : (chk 7 8 [(1, 1)] 5 3 && search 7 8 5 [(5, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_4 : (chk 7 8 [(1, 1)] 5 4 && search 7 8 5 [(5, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_5 : (chk 7 8 [(1, 1)] 5 5 && search 7 8 5 [(5, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_6 : (chk 7 8 [(1, 1)] 5 6 && search 7 8 5 [(5, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_5_7 : (chk 7 8 [(1, 1)] 5 7 && search 7 8 5 [(5, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_5 : searchY 7 8 (search 7 8 5) [(1, 1)] 5 = false :=
  searchY8 7 _ _ _ p78_1_1_5_0 p78_1_1_5_1 p78_1_1_5_2 p78_1_1_5_3 p78_1_1_5_4 p78_1_1_5_5 p78_1_1_5_6 p78_1_1_5_7
theorem p78_1_1_6_0 : (chk 7 8 [(1, 1)] 6 0 && search 7 8 5 [(6, 0), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_1 : (chk 7 8 [(1, 1)] 6 1 && search 7 8 5 [(6, 1), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_2 : (chk 7 8 [(1, 1)] 6 2 && search 7 8 5 [(6, 2), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_3 : (chk 7 8 [(1, 1)] 6 3 && search 7 8 5 [(6, 3), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_4 : (chk 7 8 [(1, 1)] 6 4 && search 7 8 5 [(6, 4), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_5 : (chk 7 8 [(1, 1)] 6 5 && search 7 8 5 [(6, 5), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_6 : (chk 7 8 [(1, 1)] 6 6 && search 7 8 5 [(6, 6), (1, 1)]) = false := by decide +kernel
theorem p78_1_1_6_7 : (chk 7 8 [(1, 1)] 6 7 && search 7 8 5 [(6, 7), (1, 1)]) = false := by decide +kernel
theorem c78_1_1_6 : searchY 7 8 (search 7 8 5) [(1, 1)] 6 = false :=
  searchY8 7 _ _ _ p78_1_1_6_0 p78_1_1_6_1 p78_1_1_6_2 p78_1_1_6_3 p78_1_1_6_4 p78_1_1_6_5 p78_1_1_6_6 p78_1_1_6_7
theorem p78_1_2_0_0 : (chk 7 8 [(1, 2)] 0 0 && search 7 8 5 [(0, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_1 : (chk 7 8 [(1, 2)] 0 1 && search 7 8 5 [(0, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_2 : (chk 7 8 [(1, 2)] 0 2 && search 7 8 5 [(0, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_3 : (chk 7 8 [(1, 2)] 0 3 && search 7 8 5 [(0, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_4 : (chk 7 8 [(1, 2)] 0 4 && search 7 8 5 [(0, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_5 : (chk 7 8 [(1, 2)] 0 5 && search 7 8 5 [(0, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_6 : (chk 7 8 [(1, 2)] 0 6 && search 7 8 5 [(0, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_0_7 : (chk 7 8 [(1, 2)] 0 7 && search 7 8 5 [(0, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_0 : searchY 7 8 (search 7 8 5) [(1, 2)] 0 = false :=
  searchY8 7 _ _ _ p78_1_2_0_0 p78_1_2_0_1 p78_1_2_0_2 p78_1_2_0_3 p78_1_2_0_4 p78_1_2_0_5 p78_1_2_0_6 p78_1_2_0_7
theorem p78_1_2_1_0 : (chk 7 8 [(1, 2)] 1 0 && search 7 8 5 [(1, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_1 : (chk 7 8 [(1, 2)] 1 1 && search 7 8 5 [(1, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_2 : (chk 7 8 [(1, 2)] 1 2 && search 7 8 5 [(1, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_3 : (chk 7 8 [(1, 2)] 1 3 && search 7 8 5 [(1, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_4 : (chk 7 8 [(1, 2)] 1 4 && search 7 8 5 [(1, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_5 : (chk 7 8 [(1, 2)] 1 5 && search 7 8 5 [(1, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_6 : (chk 7 8 [(1, 2)] 1 6 && search 7 8 5 [(1, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_1_7 : (chk 7 8 [(1, 2)] 1 7 && search 7 8 5 [(1, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_1 : searchY 7 8 (search 7 8 5) [(1, 2)] 1 = false :=
  searchY8 7 _ _ _ p78_1_2_1_0 p78_1_2_1_1 p78_1_2_1_2 p78_1_2_1_3 p78_1_2_1_4 p78_1_2_1_5 p78_1_2_1_6 p78_1_2_1_7
theorem p78_1_2_2_0 : (chk 7 8 [(1, 2)] 2 0 && search 7 8 5 [(2, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_1 : (chk 7 8 [(1, 2)] 2 1 && search 7 8 5 [(2, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_2 : (chk 7 8 [(1, 2)] 2 2 && search 7 8 5 [(2, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_3 : (chk 7 8 [(1, 2)] 2 3 && search 7 8 5 [(2, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_4 : (chk 7 8 [(1, 2)] 2 4 && search 7 8 5 [(2, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_5 : (chk 7 8 [(1, 2)] 2 5 && search 7 8 5 [(2, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_6 : (chk 7 8 [(1, 2)] 2 6 && search 7 8 5 [(2, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_2_7 : (chk 7 8 [(1, 2)] 2 7 && search 7 8 5 [(2, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_2 : searchY 7 8 (search 7 8 5) [(1, 2)] 2 = false :=
  searchY8 7 _ _ _ p78_1_2_2_0 p78_1_2_2_1 p78_1_2_2_2 p78_1_2_2_3 p78_1_2_2_4 p78_1_2_2_5 p78_1_2_2_6 p78_1_2_2_7
theorem p78_1_2_3_0 : (chk 7 8 [(1, 2)] 3 0 && search 7 8 5 [(3, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_1 : (chk 7 8 [(1, 2)] 3 1 && search 7 8 5 [(3, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_2 : (chk 7 8 [(1, 2)] 3 2 && search 7 8 5 [(3, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_3 : (chk 7 8 [(1, 2)] 3 3 && search 7 8 5 [(3, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_4 : (chk 7 8 [(1, 2)] 3 4 && search 7 8 5 [(3, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_5 : (chk 7 8 [(1, 2)] 3 5 && search 7 8 5 [(3, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_6 : (chk 7 8 [(1, 2)] 3 6 && search 7 8 5 [(3, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_3_7 : (chk 7 8 [(1, 2)] 3 7 && search 7 8 5 [(3, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_3 : searchY 7 8 (search 7 8 5) [(1, 2)] 3 = false :=
  searchY8 7 _ _ _ p78_1_2_3_0 p78_1_2_3_1 p78_1_2_3_2 p78_1_2_3_3 p78_1_2_3_4 p78_1_2_3_5 p78_1_2_3_6 p78_1_2_3_7
theorem p78_1_2_4_0 : (chk 7 8 [(1, 2)] 4 0 && search 7 8 5 [(4, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_1 : (chk 7 8 [(1, 2)] 4 1 && search 7 8 5 [(4, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_2 : (chk 7 8 [(1, 2)] 4 2 && search 7 8 5 [(4, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_3 : (chk 7 8 [(1, 2)] 4 3 && search 7 8 5 [(4, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_4 : (chk 7 8 [(1, 2)] 4 4 && search 7 8 5 [(4, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_5 : (chk 7 8 [(1, 2)] 4 5 && search 7 8 5 [(4, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_6 : (chk 7 8 [(1, 2)] 4 6 && search 7 8 5 [(4, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_4_7 : (chk 7 8 [(1, 2)] 4 7 && search 7 8 5 [(4, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_4 : searchY 7 8 (search 7 8 5) [(1, 2)] 4 = false :=
  searchY8 7 _ _ _ p78_1_2_4_0 p78_1_2_4_1 p78_1_2_4_2 p78_1_2_4_3 p78_1_2_4_4 p78_1_2_4_5 p78_1_2_4_6 p78_1_2_4_7
theorem p78_1_2_5_0 : (chk 7 8 [(1, 2)] 5 0 && search 7 8 5 [(5, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_1 : (chk 7 8 [(1, 2)] 5 1 && search 7 8 5 [(5, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_2 : (chk 7 8 [(1, 2)] 5 2 && search 7 8 5 [(5, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_3 : (chk 7 8 [(1, 2)] 5 3 && search 7 8 5 [(5, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_4 : (chk 7 8 [(1, 2)] 5 4 && search 7 8 5 [(5, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_5 : (chk 7 8 [(1, 2)] 5 5 && search 7 8 5 [(5, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_6 : (chk 7 8 [(1, 2)] 5 6 && search 7 8 5 [(5, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_5_7 : (chk 7 8 [(1, 2)] 5 7 && search 7 8 5 [(5, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_5 : searchY 7 8 (search 7 8 5) [(1, 2)] 5 = false :=
  searchY8 7 _ _ _ p78_1_2_5_0 p78_1_2_5_1 p78_1_2_5_2 p78_1_2_5_3 p78_1_2_5_4 p78_1_2_5_5 p78_1_2_5_6 p78_1_2_5_7
theorem p78_1_2_6_0 : (chk 7 8 [(1, 2)] 6 0 && search 7 8 5 [(6, 0), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_1 : (chk 7 8 [(1, 2)] 6 1 && search 7 8 5 [(6, 1), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_2 : (chk 7 8 [(1, 2)] 6 2 && search 7 8 5 [(6, 2), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_3 : (chk 7 8 [(1, 2)] 6 3 && search 7 8 5 [(6, 3), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_4 : (chk 7 8 [(1, 2)] 6 4 && search 7 8 5 [(6, 4), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_5 : (chk 7 8 [(1, 2)] 6 5 && search 7 8 5 [(6, 5), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_6 : (chk 7 8 [(1, 2)] 6 6 && search 7 8 5 [(6, 6), (1, 2)]) = false := by decide +kernel
theorem p78_1_2_6_7 : (chk 7 8 [(1, 2)] 6 7 && search 7 8 5 [(6, 7), (1, 2)]) = false := by decide +kernel
theorem c78_1_2_6 : searchY 7 8 (search 7 8 5) [(1, 2)] 6 = false :=
  searchY8 7 _ _ _ p78_1_2_6_0 p78_1_2_6_1 p78_1_2_6_2 p78_1_2_6_3 p78_1_2_6_4 p78_1_2_6_5 p78_1_2_6_6 p78_1_2_6_7
theorem p78_1_3_0_0 : (chk 7 8 [(1, 3)] 0 0 && search 7 8 5 [(0, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_1 : (chk 7 8 [(1, 3)] 0 1 && search 7 8 5 [(0, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_2 : (chk 7 8 [(1, 3)] 0 2 && search 7 8 5 [(0, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_3 : (chk 7 8 [(1, 3)] 0 3 && search 7 8 5 [(0, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_4 : (chk 7 8 [(1, 3)] 0 4 && search 7 8 5 [(0, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_5 : (chk 7 8 [(1, 3)] 0 5 && search 7 8 5 [(0, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_6 : (chk 7 8 [(1, 3)] 0 6 && search 7 8 5 [(0, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_0_7 : (chk 7 8 [(1, 3)] 0 7 && search 7 8 5 [(0, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_0 : searchY 7 8 (search 7 8 5) [(1, 3)] 0 = false :=
  searchY8 7 _ _ _ p78_1_3_0_0 p78_1_3_0_1 p78_1_3_0_2 p78_1_3_0_3 p78_1_3_0_4 p78_1_3_0_5 p78_1_3_0_6 p78_1_3_0_7
theorem p78_1_3_1_0 : (chk 7 8 [(1, 3)] 1 0 && search 7 8 5 [(1, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_1 : (chk 7 8 [(1, 3)] 1 1 && search 7 8 5 [(1, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_2 : (chk 7 8 [(1, 3)] 1 2 && search 7 8 5 [(1, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_3 : (chk 7 8 [(1, 3)] 1 3 && search 7 8 5 [(1, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_4 : (chk 7 8 [(1, 3)] 1 4 && search 7 8 5 [(1, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_5 : (chk 7 8 [(1, 3)] 1 5 && search 7 8 5 [(1, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_6 : (chk 7 8 [(1, 3)] 1 6 && search 7 8 5 [(1, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_1_7 : (chk 7 8 [(1, 3)] 1 7 && search 7 8 5 [(1, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_1 : searchY 7 8 (search 7 8 5) [(1, 3)] 1 = false :=
  searchY8 7 _ _ _ p78_1_3_1_0 p78_1_3_1_1 p78_1_3_1_2 p78_1_3_1_3 p78_1_3_1_4 p78_1_3_1_5 p78_1_3_1_6 p78_1_3_1_7
theorem p78_1_3_2_0 : (chk 7 8 [(1, 3)] 2 0 && search 7 8 5 [(2, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_1 : (chk 7 8 [(1, 3)] 2 1 && search 7 8 5 [(2, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_2 : (chk 7 8 [(1, 3)] 2 2 && search 7 8 5 [(2, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_3 : (chk 7 8 [(1, 3)] 2 3 && search 7 8 5 [(2, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_4 : (chk 7 8 [(1, 3)] 2 4 && search 7 8 5 [(2, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_5 : (chk 7 8 [(1, 3)] 2 5 && search 7 8 5 [(2, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_6 : (chk 7 8 [(1, 3)] 2 6 && search 7 8 5 [(2, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_2_7 : (chk 7 8 [(1, 3)] 2 7 && search 7 8 5 [(2, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_2 : searchY 7 8 (search 7 8 5) [(1, 3)] 2 = false :=
  searchY8 7 _ _ _ p78_1_3_2_0 p78_1_3_2_1 p78_1_3_2_2 p78_1_3_2_3 p78_1_3_2_4 p78_1_3_2_5 p78_1_3_2_6 p78_1_3_2_7
theorem p78_1_3_3_0 : (chk 7 8 [(1, 3)] 3 0 && search 7 8 5 [(3, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_1 : (chk 7 8 [(1, 3)] 3 1 && search 7 8 5 [(3, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_2 : (chk 7 8 [(1, 3)] 3 2 && search 7 8 5 [(3, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_3 : (chk 7 8 [(1, 3)] 3 3 && search 7 8 5 [(3, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_4 : (chk 7 8 [(1, 3)] 3 4 && search 7 8 5 [(3, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_5 : (chk 7 8 [(1, 3)] 3 5 && search 7 8 5 [(3, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_6 : (chk 7 8 [(1, 3)] 3 6 && search 7 8 5 [(3, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_3_7 : (chk 7 8 [(1, 3)] 3 7 && search 7 8 5 [(3, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_3 : searchY 7 8 (search 7 8 5) [(1, 3)] 3 = false :=
  searchY8 7 _ _ _ p78_1_3_3_0 p78_1_3_3_1 p78_1_3_3_2 p78_1_3_3_3 p78_1_3_3_4 p78_1_3_3_5 p78_1_3_3_6 p78_1_3_3_7
theorem p78_1_3_4_0 : (chk 7 8 [(1, 3)] 4 0 && search 7 8 5 [(4, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_1 : (chk 7 8 [(1, 3)] 4 1 && search 7 8 5 [(4, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_2 : (chk 7 8 [(1, 3)] 4 2 && search 7 8 5 [(4, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_3 : (chk 7 8 [(1, 3)] 4 3 && search 7 8 5 [(4, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_4 : (chk 7 8 [(1, 3)] 4 4 && search 7 8 5 [(4, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_5 : (chk 7 8 [(1, 3)] 4 5 && search 7 8 5 [(4, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_6 : (chk 7 8 [(1, 3)] 4 6 && search 7 8 5 [(4, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_4_7 : (chk 7 8 [(1, 3)] 4 7 && search 7 8 5 [(4, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_4 : searchY 7 8 (search 7 8 5) [(1, 3)] 4 = false :=
  searchY8 7 _ _ _ p78_1_3_4_0 p78_1_3_4_1 p78_1_3_4_2 p78_1_3_4_3 p78_1_3_4_4 p78_1_3_4_5 p78_1_3_4_6 p78_1_3_4_7
theorem p78_1_3_5_0 : (chk 7 8 [(1, 3)] 5 0 && search 7 8 5 [(5, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_1 : (chk 7 8 [(1, 3)] 5 1 && search 7 8 5 [(5, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_2 : (chk 7 8 [(1, 3)] 5 2 && search 7 8 5 [(5, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_3 : (chk 7 8 [(1, 3)] 5 3 && search 7 8 5 [(5, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_4 : (chk 7 8 [(1, 3)] 5 4 && search 7 8 5 [(5, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_5 : (chk 7 8 [(1, 3)] 5 5 && search 7 8 5 [(5, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_6 : (chk 7 8 [(1, 3)] 5 6 && search 7 8 5 [(5, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_5_7 : (chk 7 8 [(1, 3)] 5 7 && search 7 8 5 [(5, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_5 : searchY 7 8 (search 7 8 5) [(1, 3)] 5 = false :=
  searchY8 7 _ _ _ p78_1_3_5_0 p78_1_3_5_1 p78_1_3_5_2 p78_1_3_5_3 p78_1_3_5_4 p78_1_3_5_5 p78_1_3_5_6 p78_1_3_5_7
theorem p78_1_3_6_0 : (chk 7 8 [(1, 3)] 6 0 && search 7 8 5 [(6, 0), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_1 : (chk 7 8 [(1, 3)] 6 1 && search 7 8 5 [(6, 1), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_2 : (chk 7 8 [(1, 3)] 6 2 && search 7 8 5 [(6, 2), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_3 : (chk 7 8 [(1, 3)] 6 3 && search 7 8 5 [(6, 3), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_4 : (chk 7 8 [(1, 3)] 6 4 && search 7 8 5 [(6, 4), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_5 : (chk 7 8 [(1, 3)] 6 5 && search 7 8 5 [(6, 5), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_6 : (chk 7 8 [(1, 3)] 6 6 && search 7 8 5 [(6, 6), (1, 3)]) = false := by decide +kernel
theorem p78_1_3_6_7 : (chk 7 8 [(1, 3)] 6 7 && search 7 8 5 [(6, 7), (1, 3)]) = false := by decide +kernel
theorem c78_1_3_6 : searchY 7 8 (search 7 8 5) [(1, 3)] 6 = false :=
  searchY8 7 _ _ _ p78_1_3_6_0 p78_1_3_6_1 p78_1_3_6_2 p78_1_3_6_3 p78_1_3_6_4 p78_1_3_6_5 p78_1_3_6_6 p78_1_3_6_7
theorem p78_2_0_0_0 : (chk 7 8 [(2, 0)] 0 0 && search 7 8 5 [(0, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_1 : (chk 7 8 [(2, 0)] 0 1 && search 7 8 5 [(0, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_2 : (chk 7 8 [(2, 0)] 0 2 && search 7 8 5 [(0, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_3 : (chk 7 8 [(2, 0)] 0 3 && search 7 8 5 [(0, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_4 : (chk 7 8 [(2, 0)] 0 4 && search 7 8 5 [(0, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_5 : (chk 7 8 [(2, 0)] 0 5 && search 7 8 5 [(0, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_6 : (chk 7 8 [(2, 0)] 0 6 && search 7 8 5 [(0, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_0_7 : (chk 7 8 [(2, 0)] 0 7 && search 7 8 5 [(0, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_0 : searchY 7 8 (search 7 8 5) [(2, 0)] 0 = false :=
  searchY8 7 _ _ _ p78_2_0_0_0 p78_2_0_0_1 p78_2_0_0_2 p78_2_0_0_3 p78_2_0_0_4 p78_2_0_0_5 p78_2_0_0_6 p78_2_0_0_7
theorem p78_2_0_1_0 : (chk 7 8 [(2, 0)] 1 0 && search 7 8 5 [(1, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_1 : (chk 7 8 [(2, 0)] 1 1 && search 7 8 5 [(1, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_2 : (chk 7 8 [(2, 0)] 1 2 && search 7 8 5 [(1, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_3 : (chk 7 8 [(2, 0)] 1 3 && search 7 8 5 [(1, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_4 : (chk 7 8 [(2, 0)] 1 4 && search 7 8 5 [(1, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_5 : (chk 7 8 [(2, 0)] 1 5 && search 7 8 5 [(1, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_6 : (chk 7 8 [(2, 0)] 1 6 && search 7 8 5 [(1, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_1_7 : (chk 7 8 [(2, 0)] 1 7 && search 7 8 5 [(1, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_1 : searchY 7 8 (search 7 8 5) [(2, 0)] 1 = false :=
  searchY8 7 _ _ _ p78_2_0_1_0 p78_2_0_1_1 p78_2_0_1_2 p78_2_0_1_3 p78_2_0_1_4 p78_2_0_1_5 p78_2_0_1_6 p78_2_0_1_7
theorem p78_2_0_2_0 : (chk 7 8 [(2, 0)] 2 0 && search 7 8 5 [(2, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_1 : (chk 7 8 [(2, 0)] 2 1 && search 7 8 5 [(2, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_2 : (chk 7 8 [(2, 0)] 2 2 && search 7 8 5 [(2, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_3 : (chk 7 8 [(2, 0)] 2 3 && search 7 8 5 [(2, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_4 : (chk 7 8 [(2, 0)] 2 4 && search 7 8 5 [(2, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_5 : (chk 7 8 [(2, 0)] 2 5 && search 7 8 5 [(2, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_6 : (chk 7 8 [(2, 0)] 2 6 && search 7 8 5 [(2, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_2_7 : (chk 7 8 [(2, 0)] 2 7 && search 7 8 5 [(2, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_2 : searchY 7 8 (search 7 8 5) [(2, 0)] 2 = false :=
  searchY8 7 _ _ _ p78_2_0_2_0 p78_2_0_2_1 p78_2_0_2_2 p78_2_0_2_3 p78_2_0_2_4 p78_2_0_2_5 p78_2_0_2_6 p78_2_0_2_7
theorem p78_2_0_3_0 : (chk 7 8 [(2, 0)] 3 0 && search 7 8 5 [(3, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_1 : (chk 7 8 [(2, 0)] 3 1 && search 7 8 5 [(3, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_2 : (chk 7 8 [(2, 0)] 3 2 && search 7 8 5 [(3, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_3 : (chk 7 8 [(2, 0)] 3 3 && search 7 8 5 [(3, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_4 : (chk 7 8 [(2, 0)] 3 4 && search 7 8 5 [(3, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_5 : (chk 7 8 [(2, 0)] 3 5 && search 7 8 5 [(3, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_6 : (chk 7 8 [(2, 0)] 3 6 && search 7 8 5 [(3, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_3_7 : (chk 7 8 [(2, 0)] 3 7 && search 7 8 5 [(3, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_3 : searchY 7 8 (search 7 8 5) [(2, 0)] 3 = false :=
  searchY8 7 _ _ _ p78_2_0_3_0 p78_2_0_3_1 p78_2_0_3_2 p78_2_0_3_3 p78_2_0_3_4 p78_2_0_3_5 p78_2_0_3_6 p78_2_0_3_7
theorem p78_2_0_4_0 : (chk 7 8 [(2, 0)] 4 0 && search 7 8 5 [(4, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_1 : (chk 7 8 [(2, 0)] 4 1 && search 7 8 5 [(4, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_2 : (chk 7 8 [(2, 0)] 4 2 && search 7 8 5 [(4, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_3 : (chk 7 8 [(2, 0)] 4 3 && search 7 8 5 [(4, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_4 : (chk 7 8 [(2, 0)] 4 4 && search 7 8 5 [(4, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_5 : (chk 7 8 [(2, 0)] 4 5 && search 7 8 5 [(4, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_6 : (chk 7 8 [(2, 0)] 4 6 && search 7 8 5 [(4, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_4_7 : (chk 7 8 [(2, 0)] 4 7 && search 7 8 5 [(4, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_4 : searchY 7 8 (search 7 8 5) [(2, 0)] 4 = false :=
  searchY8 7 _ _ _ p78_2_0_4_0 p78_2_0_4_1 p78_2_0_4_2 p78_2_0_4_3 p78_2_0_4_4 p78_2_0_4_5 p78_2_0_4_6 p78_2_0_4_7
theorem p78_2_0_5_0 : (chk 7 8 [(2, 0)] 5 0 && search 7 8 5 [(5, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_1 : (chk 7 8 [(2, 0)] 5 1 && search 7 8 5 [(5, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_2 : (chk 7 8 [(2, 0)] 5 2 && search 7 8 5 [(5, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_3 : (chk 7 8 [(2, 0)] 5 3 && search 7 8 5 [(5, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_4 : (chk 7 8 [(2, 0)] 5 4 && search 7 8 5 [(5, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_5 : (chk 7 8 [(2, 0)] 5 5 && search 7 8 5 [(5, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_6 : (chk 7 8 [(2, 0)] 5 6 && search 7 8 5 [(5, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_5_7 : (chk 7 8 [(2, 0)] 5 7 && search 7 8 5 [(5, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_5 : searchY 7 8 (search 7 8 5) [(2, 0)] 5 = false :=
  searchY8 7 _ _ _ p78_2_0_5_0 p78_2_0_5_1 p78_2_0_5_2 p78_2_0_5_3 p78_2_0_5_4 p78_2_0_5_5 p78_2_0_5_6 p78_2_0_5_7
theorem p78_2_0_6_0 : (chk 7 8 [(2, 0)] 6 0 && search 7 8 5 [(6, 0), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_1 : (chk 7 8 [(2, 0)] 6 1 && search 7 8 5 [(6, 1), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_2 : (chk 7 8 [(2, 0)] 6 2 && search 7 8 5 [(6, 2), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_3 : (chk 7 8 [(2, 0)] 6 3 && search 7 8 5 [(6, 3), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_4 : (chk 7 8 [(2, 0)] 6 4 && search 7 8 5 [(6, 4), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_5 : (chk 7 8 [(2, 0)] 6 5 && search 7 8 5 [(6, 5), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_6 : (chk 7 8 [(2, 0)] 6 6 && search 7 8 5 [(6, 6), (2, 0)]) = false := by decide +kernel
theorem p78_2_0_6_7 : (chk 7 8 [(2, 0)] 6 7 && search 7 8 5 [(6, 7), (2, 0)]) = false := by decide +kernel
theorem c78_2_0_6 : searchY 7 8 (search 7 8 5) [(2, 0)] 6 = false :=
  searchY8 7 _ _ _ p78_2_0_6_0 p78_2_0_6_1 p78_2_0_6_2 p78_2_0_6_3 p78_2_0_6_4 p78_2_0_6_5 p78_2_0_6_6 p78_2_0_6_7
theorem p78_2_1_0_0 : (chk 7 8 [(2, 1)] 0 0 && search 7 8 5 [(0, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_1 : (chk 7 8 [(2, 1)] 0 1 && search 7 8 5 [(0, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_2 : (chk 7 8 [(2, 1)] 0 2 && search 7 8 5 [(0, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_3 : (chk 7 8 [(2, 1)] 0 3 && search 7 8 5 [(0, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_4 : (chk 7 8 [(2, 1)] 0 4 && search 7 8 5 [(0, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_5 : (chk 7 8 [(2, 1)] 0 5 && search 7 8 5 [(0, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_6 : (chk 7 8 [(2, 1)] 0 6 && search 7 8 5 [(0, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_0_7 : (chk 7 8 [(2, 1)] 0 7 && search 7 8 5 [(0, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_0 : searchY 7 8 (search 7 8 5) [(2, 1)] 0 = false :=
  searchY8 7 _ _ _ p78_2_1_0_0 p78_2_1_0_1 p78_2_1_0_2 p78_2_1_0_3 p78_2_1_0_4 p78_2_1_0_5 p78_2_1_0_6 p78_2_1_0_7
theorem p78_2_1_1_0 : (chk 7 8 [(2, 1)] 1 0 && search 7 8 5 [(1, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_1 : (chk 7 8 [(2, 1)] 1 1 && search 7 8 5 [(1, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_2 : (chk 7 8 [(2, 1)] 1 2 && search 7 8 5 [(1, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_3 : (chk 7 8 [(2, 1)] 1 3 && search 7 8 5 [(1, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_4 : (chk 7 8 [(2, 1)] 1 4 && search 7 8 5 [(1, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_5 : (chk 7 8 [(2, 1)] 1 5 && search 7 8 5 [(1, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_6 : (chk 7 8 [(2, 1)] 1 6 && search 7 8 5 [(1, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_1_7 : (chk 7 8 [(2, 1)] 1 7 && search 7 8 5 [(1, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_1 : searchY 7 8 (search 7 8 5) [(2, 1)] 1 = false :=
  searchY8 7 _ _ _ p78_2_1_1_0 p78_2_1_1_1 p78_2_1_1_2 p78_2_1_1_3 p78_2_1_1_4 p78_2_1_1_5 p78_2_1_1_6 p78_2_1_1_7
theorem p78_2_1_2_0 : (chk 7 8 [(2, 1)] 2 0 && search 7 8 5 [(2, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_1 : (chk 7 8 [(2, 1)] 2 1 && search 7 8 5 [(2, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_2 : (chk 7 8 [(2, 1)] 2 2 && search 7 8 5 [(2, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_3 : (chk 7 8 [(2, 1)] 2 3 && search 7 8 5 [(2, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_4 : (chk 7 8 [(2, 1)] 2 4 && search 7 8 5 [(2, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_5 : (chk 7 8 [(2, 1)] 2 5 && search 7 8 5 [(2, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_6 : (chk 7 8 [(2, 1)] 2 6 && search 7 8 5 [(2, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_2_7 : (chk 7 8 [(2, 1)] 2 7 && search 7 8 5 [(2, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_2 : searchY 7 8 (search 7 8 5) [(2, 1)] 2 = false :=
  searchY8 7 _ _ _ p78_2_1_2_0 p78_2_1_2_1 p78_2_1_2_2 p78_2_1_2_3 p78_2_1_2_4 p78_2_1_2_5 p78_2_1_2_6 p78_2_1_2_7
theorem p78_2_1_3_0 : (chk 7 8 [(2, 1)] 3 0 && search 7 8 5 [(3, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_1 : (chk 7 8 [(2, 1)] 3 1 && search 7 8 5 [(3, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_2 : (chk 7 8 [(2, 1)] 3 2 && search 7 8 5 [(3, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_3 : (chk 7 8 [(2, 1)] 3 3 && search 7 8 5 [(3, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_4 : (chk 7 8 [(2, 1)] 3 4 && search 7 8 5 [(3, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_5 : (chk 7 8 [(2, 1)] 3 5 && search 7 8 5 [(3, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_6 : (chk 7 8 [(2, 1)] 3 6 && search 7 8 5 [(3, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_3_7 : (chk 7 8 [(2, 1)] 3 7 && search 7 8 5 [(3, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_3 : searchY 7 8 (search 7 8 5) [(2, 1)] 3 = false :=
  searchY8 7 _ _ _ p78_2_1_3_0 p78_2_1_3_1 p78_2_1_3_2 p78_2_1_3_3 p78_2_1_3_4 p78_2_1_3_5 p78_2_1_3_6 p78_2_1_3_7
theorem p78_2_1_4_0 : (chk 7 8 [(2, 1)] 4 0 && search 7 8 5 [(4, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_1 : (chk 7 8 [(2, 1)] 4 1 && search 7 8 5 [(4, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_2 : (chk 7 8 [(2, 1)] 4 2 && search 7 8 5 [(4, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_3 : (chk 7 8 [(2, 1)] 4 3 && search 7 8 5 [(4, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_4 : (chk 7 8 [(2, 1)] 4 4 && search 7 8 5 [(4, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_5 : (chk 7 8 [(2, 1)] 4 5 && search 7 8 5 [(4, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_6 : (chk 7 8 [(2, 1)] 4 6 && search 7 8 5 [(4, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_4_7 : (chk 7 8 [(2, 1)] 4 7 && search 7 8 5 [(4, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_4 : searchY 7 8 (search 7 8 5) [(2, 1)] 4 = false :=
  searchY8 7 _ _ _ p78_2_1_4_0 p78_2_1_4_1 p78_2_1_4_2 p78_2_1_4_3 p78_2_1_4_4 p78_2_1_4_5 p78_2_1_4_6 p78_2_1_4_7
theorem p78_2_1_5_0 : (chk 7 8 [(2, 1)] 5 0 && search 7 8 5 [(5, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_1 : (chk 7 8 [(2, 1)] 5 1 && search 7 8 5 [(5, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_2 : (chk 7 8 [(2, 1)] 5 2 && search 7 8 5 [(5, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_3 : (chk 7 8 [(2, 1)] 5 3 && search 7 8 5 [(5, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_4 : (chk 7 8 [(2, 1)] 5 4 && search 7 8 5 [(5, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_5 : (chk 7 8 [(2, 1)] 5 5 && search 7 8 5 [(5, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_6 : (chk 7 8 [(2, 1)] 5 6 && search 7 8 5 [(5, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_5_7 : (chk 7 8 [(2, 1)] 5 7 && search 7 8 5 [(5, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_5 : searchY 7 8 (search 7 8 5) [(2, 1)] 5 = false :=
  searchY8 7 _ _ _ p78_2_1_5_0 p78_2_1_5_1 p78_2_1_5_2 p78_2_1_5_3 p78_2_1_5_4 p78_2_1_5_5 p78_2_1_5_6 p78_2_1_5_7
theorem p78_2_1_6_0 : (chk 7 8 [(2, 1)] 6 0 && search 7 8 5 [(6, 0), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_1 : (chk 7 8 [(2, 1)] 6 1 && search 7 8 5 [(6, 1), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_2 : (chk 7 8 [(2, 1)] 6 2 && search 7 8 5 [(6, 2), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_3 : (chk 7 8 [(2, 1)] 6 3 && search 7 8 5 [(6, 3), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_4 : (chk 7 8 [(2, 1)] 6 4 && search 7 8 5 [(6, 4), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_5 : (chk 7 8 [(2, 1)] 6 5 && search 7 8 5 [(6, 5), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_6 : (chk 7 8 [(2, 1)] 6 6 && search 7 8 5 [(6, 6), (2, 1)]) = false := by decide +kernel
theorem p78_2_1_6_7 : (chk 7 8 [(2, 1)] 6 7 && search 7 8 5 [(6, 7), (2, 1)]) = false := by decide +kernel
theorem c78_2_1_6 : searchY 7 8 (search 7 8 5) [(2, 1)] 6 = false :=
  searchY8 7 _ _ _ p78_2_1_6_0 p78_2_1_6_1 p78_2_1_6_2 p78_2_1_6_3 p78_2_1_6_4 p78_2_1_6_5 p78_2_1_6_6 p78_2_1_6_7
theorem p78_2_2_0_0 : (chk 7 8 [(2, 2)] 0 0 && search 7 8 5 [(0, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_1 : (chk 7 8 [(2, 2)] 0 1 && search 7 8 5 [(0, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_2 : (chk 7 8 [(2, 2)] 0 2 && search 7 8 5 [(0, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_3 : (chk 7 8 [(2, 2)] 0 3 && search 7 8 5 [(0, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_4 : (chk 7 8 [(2, 2)] 0 4 && search 7 8 5 [(0, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_5 : (chk 7 8 [(2, 2)] 0 5 && search 7 8 5 [(0, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_6 : (chk 7 8 [(2, 2)] 0 6 && search 7 8 5 [(0, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_0_7 : (chk 7 8 [(2, 2)] 0 7 && search 7 8 5 [(0, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_0 : searchY 7 8 (search 7 8 5) [(2, 2)] 0 = false :=
  searchY8 7 _ _ _ p78_2_2_0_0 p78_2_2_0_1 p78_2_2_0_2 p78_2_2_0_3 p78_2_2_0_4 p78_2_2_0_5 p78_2_2_0_6 p78_2_2_0_7
theorem p78_2_2_1_0 : (chk 7 8 [(2, 2)] 1 0 && search 7 8 5 [(1, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_1 : (chk 7 8 [(2, 2)] 1 1 && search 7 8 5 [(1, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_2 : (chk 7 8 [(2, 2)] 1 2 && search 7 8 5 [(1, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_3 : (chk 7 8 [(2, 2)] 1 3 && search 7 8 5 [(1, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_4 : (chk 7 8 [(2, 2)] 1 4 && search 7 8 5 [(1, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_5 : (chk 7 8 [(2, 2)] 1 5 && search 7 8 5 [(1, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_6 : (chk 7 8 [(2, 2)] 1 6 && search 7 8 5 [(1, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_1_7 : (chk 7 8 [(2, 2)] 1 7 && search 7 8 5 [(1, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_1 : searchY 7 8 (search 7 8 5) [(2, 2)] 1 = false :=
  searchY8 7 _ _ _ p78_2_2_1_0 p78_2_2_1_1 p78_2_2_1_2 p78_2_2_1_3 p78_2_2_1_4 p78_2_2_1_5 p78_2_2_1_6 p78_2_2_1_7
theorem p78_2_2_2_0 : (chk 7 8 [(2, 2)] 2 0 && search 7 8 5 [(2, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_1 : (chk 7 8 [(2, 2)] 2 1 && search 7 8 5 [(2, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_2 : (chk 7 8 [(2, 2)] 2 2 && search 7 8 5 [(2, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_3 : (chk 7 8 [(2, 2)] 2 3 && search 7 8 5 [(2, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_4 : (chk 7 8 [(2, 2)] 2 4 && search 7 8 5 [(2, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_5 : (chk 7 8 [(2, 2)] 2 5 && search 7 8 5 [(2, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_6 : (chk 7 8 [(2, 2)] 2 6 && search 7 8 5 [(2, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_2_7 : (chk 7 8 [(2, 2)] 2 7 && search 7 8 5 [(2, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_2 : searchY 7 8 (search 7 8 5) [(2, 2)] 2 = false :=
  searchY8 7 _ _ _ p78_2_2_2_0 p78_2_2_2_1 p78_2_2_2_2 p78_2_2_2_3 p78_2_2_2_4 p78_2_2_2_5 p78_2_2_2_6 p78_2_2_2_7
theorem p78_2_2_3_0 : (chk 7 8 [(2, 2)] 3 0 && search 7 8 5 [(3, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_1 : (chk 7 8 [(2, 2)] 3 1 && search 7 8 5 [(3, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_2 : (chk 7 8 [(2, 2)] 3 2 && search 7 8 5 [(3, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_3 : (chk 7 8 [(2, 2)] 3 3 && search 7 8 5 [(3, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_4 : (chk 7 8 [(2, 2)] 3 4 && search 7 8 5 [(3, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_5 : (chk 7 8 [(2, 2)] 3 5 && search 7 8 5 [(3, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_6 : (chk 7 8 [(2, 2)] 3 6 && search 7 8 5 [(3, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_3_7 : (chk 7 8 [(2, 2)] 3 7 && search 7 8 5 [(3, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_3 : searchY 7 8 (search 7 8 5) [(2, 2)] 3 = false :=
  searchY8 7 _ _ _ p78_2_2_3_0 p78_2_2_3_1 p78_2_2_3_2 p78_2_2_3_3 p78_2_2_3_4 p78_2_2_3_5 p78_2_2_3_6 p78_2_2_3_7
theorem p78_2_2_4_0 : (chk 7 8 [(2, 2)] 4 0 && search 7 8 5 [(4, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_1 : (chk 7 8 [(2, 2)] 4 1 && search 7 8 5 [(4, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_2 : (chk 7 8 [(2, 2)] 4 2 && search 7 8 5 [(4, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_3 : (chk 7 8 [(2, 2)] 4 3 && search 7 8 5 [(4, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_4 : (chk 7 8 [(2, 2)] 4 4 && search 7 8 5 [(4, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_5 : (chk 7 8 [(2, 2)] 4 5 && search 7 8 5 [(4, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_6 : (chk 7 8 [(2, 2)] 4 6 && search 7 8 5 [(4, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_4_7 : (chk 7 8 [(2, 2)] 4 7 && search 7 8 5 [(4, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_4 : searchY 7 8 (search 7 8 5) [(2, 2)] 4 = false :=
  searchY8 7 _ _ _ p78_2_2_4_0 p78_2_2_4_1 p78_2_2_4_2 p78_2_2_4_3 p78_2_2_4_4 p78_2_2_4_5 p78_2_2_4_6 p78_2_2_4_7
theorem p78_2_2_5_0 : (chk 7 8 [(2, 2)] 5 0 && search 7 8 5 [(5, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_1 : (chk 7 8 [(2, 2)] 5 1 && search 7 8 5 [(5, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_2 : (chk 7 8 [(2, 2)] 5 2 && search 7 8 5 [(5, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_3 : (chk 7 8 [(2, 2)] 5 3 && search 7 8 5 [(5, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_4 : (chk 7 8 [(2, 2)] 5 4 && search 7 8 5 [(5, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_5 : (chk 7 8 [(2, 2)] 5 5 && search 7 8 5 [(5, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_6 : (chk 7 8 [(2, 2)] 5 6 && search 7 8 5 [(5, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_5_7 : (chk 7 8 [(2, 2)] 5 7 && search 7 8 5 [(5, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_5 : searchY 7 8 (search 7 8 5) [(2, 2)] 5 = false :=
  searchY8 7 _ _ _ p78_2_2_5_0 p78_2_2_5_1 p78_2_2_5_2 p78_2_2_5_3 p78_2_2_5_4 p78_2_2_5_5 p78_2_2_5_6 p78_2_2_5_7
theorem p78_2_2_6_0 : (chk 7 8 [(2, 2)] 6 0 && search 7 8 5 [(6, 0), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_1 : (chk 7 8 [(2, 2)] 6 1 && search 7 8 5 [(6, 1), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_2 : (chk 7 8 [(2, 2)] 6 2 && search 7 8 5 [(6, 2), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_3 : (chk 7 8 [(2, 2)] 6 3 && search 7 8 5 [(6, 3), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_4 : (chk 7 8 [(2, 2)] 6 4 && search 7 8 5 [(6, 4), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_5 : (chk 7 8 [(2, 2)] 6 5 && search 7 8 5 [(6, 5), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_6 : (chk 7 8 [(2, 2)] 6 6 && search 7 8 5 [(6, 6), (2, 2)]) = false := by decide +kernel
theorem p78_2_2_6_7 : (chk 7 8 [(2, 2)] 6 7 && search 7 8 5 [(6, 7), (2, 2)]) = false := by decide +kernel
theorem c78_2_2_6 : searchY 7 8 (search 7 8 5) [(2, 2)] 6 = false :=
  searchY8 7 _ _ _ p78_2_2_6_0 p78_2_2_6_1 p78_2_2_6_2 p78_2_2_6_3 p78_2_2_6_4 p78_2_2_6_5 p78_2_2_6_6 p78_2_2_6_7
theorem p78_2_3_0_0 : (chk 7 8 [(2, 3)] 0 0 && search 7 8 5 [(0, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_1 : (chk 7 8 [(2, 3)] 0 1 && search 7 8 5 [(0, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_2 : (chk 7 8 [(2, 3)] 0 2 && search 7 8 5 [(0, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_3 : (chk 7 8 [(2, 3)] 0 3 && search 7 8 5 [(0, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_4 : (chk 7 8 [(2, 3)] 0 4 && search 7 8 5 [(0, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_5 : (chk 7 8 [(2, 3)] 0 5 && search 7 8 5 [(0, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_6 : (chk 7 8 [(2, 3)] 0 6 && search 7 8 5 [(0, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_0_7 : (chk 7 8 [(2, 3)] 0 7 && search 7 8 5 [(0, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_0 : searchY 7 8 (search 7 8 5) [(2, 3)] 0 = false :=
  searchY8 7 _ _ _ p78_2_3_0_0 p78_2_3_0_1 p78_2_3_0_2 p78_2_3_0_3 p78_2_3_0_4 p78_2_3_0_5 p78_2_3_0_6 p78_2_3_0_7
theorem p78_2_3_1_0 : (chk 7 8 [(2, 3)] 1 0 && search 7 8 5 [(1, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_1 : (chk 7 8 [(2, 3)] 1 1 && search 7 8 5 [(1, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_2 : (chk 7 8 [(2, 3)] 1 2 && search 7 8 5 [(1, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_3 : (chk 7 8 [(2, 3)] 1 3 && search 7 8 5 [(1, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_4 : (chk 7 8 [(2, 3)] 1 4 && search 7 8 5 [(1, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_5 : (chk 7 8 [(2, 3)] 1 5 && search 7 8 5 [(1, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_6 : (chk 7 8 [(2, 3)] 1 6 && search 7 8 5 [(1, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_1_7 : (chk 7 8 [(2, 3)] 1 7 && search 7 8 5 [(1, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_1 : searchY 7 8 (search 7 8 5) [(2, 3)] 1 = false :=
  searchY8 7 _ _ _ p78_2_3_1_0 p78_2_3_1_1 p78_2_3_1_2 p78_2_3_1_3 p78_2_3_1_4 p78_2_3_1_5 p78_2_3_1_6 p78_2_3_1_7
theorem p78_2_3_2_0 : (chk 7 8 [(2, 3)] 2 0 && search 7 8 5 [(2, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_1 : (chk 7 8 [(2, 3)] 2 1 && search 7 8 5 [(2, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_2 : (chk 7 8 [(2, 3)] 2 2 && search 7 8 5 [(2, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_3 : (chk 7 8 [(2, 3)] 2 3 && search 7 8 5 [(2, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_4 : (chk 7 8 [(2, 3)] 2 4 && search 7 8 5 [(2, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_5 : (chk 7 8 [(2, 3)] 2 5 && search 7 8 5 [(2, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_6 : (chk 7 8 [(2, 3)] 2 6 && search 7 8 5 [(2, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_2_7 : (chk 7 8 [(2, 3)] 2 7 && search 7 8 5 [(2, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_2 : searchY 7 8 (search 7 8 5) [(2, 3)] 2 = false :=
  searchY8 7 _ _ _ p78_2_3_2_0 p78_2_3_2_1 p78_2_3_2_2 p78_2_3_2_3 p78_2_3_2_4 p78_2_3_2_5 p78_2_3_2_6 p78_2_3_2_7
theorem p78_2_3_3_0 : (chk 7 8 [(2, 3)] 3 0 && search 7 8 5 [(3, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_1 : (chk 7 8 [(2, 3)] 3 1 && search 7 8 5 [(3, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_2 : (chk 7 8 [(2, 3)] 3 2 && search 7 8 5 [(3, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_3 : (chk 7 8 [(2, 3)] 3 3 && search 7 8 5 [(3, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_4 : (chk 7 8 [(2, 3)] 3 4 && search 7 8 5 [(3, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_5 : (chk 7 8 [(2, 3)] 3 5 && search 7 8 5 [(3, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_6 : (chk 7 8 [(2, 3)] 3 6 && search 7 8 5 [(3, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_3_7 : (chk 7 8 [(2, 3)] 3 7 && search 7 8 5 [(3, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_3 : searchY 7 8 (search 7 8 5) [(2, 3)] 3 = false :=
  searchY8 7 _ _ _ p78_2_3_3_0 p78_2_3_3_1 p78_2_3_3_2 p78_2_3_3_3 p78_2_3_3_4 p78_2_3_3_5 p78_2_3_3_6 p78_2_3_3_7
theorem p78_2_3_4_0 : (chk 7 8 [(2, 3)] 4 0 && search 7 8 5 [(4, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_1 : (chk 7 8 [(2, 3)] 4 1 && search 7 8 5 [(4, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_2 : (chk 7 8 [(2, 3)] 4 2 && search 7 8 5 [(4, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_3 : (chk 7 8 [(2, 3)] 4 3 && search 7 8 5 [(4, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_4 : (chk 7 8 [(2, 3)] 4 4 && search 7 8 5 [(4, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_5 : (chk 7 8 [(2, 3)] 4 5 && search 7 8 5 [(4, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_6 : (chk 7 8 [(2, 3)] 4 6 && search 7 8 5 [(4, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_4_7 : (chk 7 8 [(2, 3)] 4 7 && search 7 8 5 [(4, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_4 : searchY 7 8 (search 7 8 5) [(2, 3)] 4 = false :=
  searchY8 7 _ _ _ p78_2_3_4_0 p78_2_3_4_1 p78_2_3_4_2 p78_2_3_4_3 p78_2_3_4_4 p78_2_3_4_5 p78_2_3_4_6 p78_2_3_4_7
theorem p78_2_3_5_0 : (chk 7 8 [(2, 3)] 5 0 && search 7 8 5 [(5, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_1 : (chk 7 8 [(2, 3)] 5 1 && search 7 8 5 [(5, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_2 : (chk 7 8 [(2, 3)] 5 2 && search 7 8 5 [(5, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_3 : (chk 7 8 [(2, 3)] 5 3 && search 7 8 5 [(5, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_4 : (chk 7 8 [(2, 3)] 5 4 && search 7 8 5 [(5, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_5 : (chk 7 8 [(2, 3)] 5 5 && search 7 8 5 [(5, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_6 : (chk 7 8 [(2, 3)] 5 6 && search 7 8 5 [(5, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_5_7 : (chk 7 8 [(2, 3)] 5 7 && search 7 8 5 [(5, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_5 : searchY 7 8 (search 7 8 5) [(2, 3)] 5 = false :=
  searchY8 7 _ _ _ p78_2_3_5_0 p78_2_3_5_1 p78_2_3_5_2 p78_2_3_5_3 p78_2_3_5_4 p78_2_3_5_5 p78_2_3_5_6 p78_2_3_5_7
theorem p78_2_3_6_0 : (chk 7 8 [(2, 3)] 6 0 && search 7 8 5 [(6, 0), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_1 : (chk 7 8 [(2, 3)] 6 1 && search 7 8 5 [(6, 1), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_2 : (chk 7 8 [(2, 3)] 6 2 && search 7 8 5 [(6, 2), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_3 : (chk 7 8 [(2, 3)] 6 3 && search 7 8 5 [(6, 3), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_4 : (chk 7 8 [(2, 3)] 6 4 && search 7 8 5 [(6, 4), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_5 : (chk 7 8 [(2, 3)] 6 5 && search 7 8 5 [(6, 5), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_6 : (chk 7 8 [(2, 3)] 6 6 && search 7 8 5 [(6, 6), (2, 3)]) = false := by decide +kernel
theorem p78_2_3_6_7 : (chk 7 8 [(2, 3)] 6 7 && search 7 8 5 [(6, 7), (2, 3)]) = false := by decide +kernel
theorem c78_2_3_6 : searchY 7 8 (search 7 8 5) [(2, 3)] 6 = false :=
  searchY8 7 _ _ _ p78_2_3_6_0 p78_2_3_6_1 p78_2_3_6_2 p78_2_3_6_3 p78_2_3_6_4 p78_2_3_6_5 p78_2_3_6_6 p78_2_3_6_7
theorem p78_3_0_0_0 : (chk 7 8 [(3, 0)] 0 0 && search 7 8 5 [(0, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_1 : (chk 7 8 [(3, 0)] 0 1 && search 7 8 5 [(0, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_2 : (chk 7 8 [(3, 0)] 0 2 && search 7 8 5 [(0, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_3 : (chk 7 8 [(3, 0)] 0 3 && search 7 8 5 [(0, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_4 : (chk 7 8 [(3, 0)] 0 4 && search 7 8 5 [(0, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_5 : (chk 7 8 [(3, 0)] 0 5 && search 7 8 5 [(0, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_6 : (chk 7 8 [(3, 0)] 0 6 && search 7 8 5 [(0, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_0_7 : (chk 7 8 [(3, 0)] 0 7 && search 7 8 5 [(0, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_0 : searchY 7 8 (search 7 8 5) [(3, 0)] 0 = false :=
  searchY8 7 _ _ _ p78_3_0_0_0 p78_3_0_0_1 p78_3_0_0_2 p78_3_0_0_3 p78_3_0_0_4 p78_3_0_0_5 p78_3_0_0_6 p78_3_0_0_7
theorem p78_3_0_1_0 : (chk 7 8 [(3, 0)] 1 0 && search 7 8 5 [(1, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_1 : (chk 7 8 [(3, 0)] 1 1 && search 7 8 5 [(1, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_2 : (chk 7 8 [(3, 0)] 1 2 && search 7 8 5 [(1, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_3 : (chk 7 8 [(3, 0)] 1 3 && search 7 8 5 [(1, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_4 : (chk 7 8 [(3, 0)] 1 4 && search 7 8 5 [(1, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_5 : (chk 7 8 [(3, 0)] 1 5 && search 7 8 5 [(1, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_6 : (chk 7 8 [(3, 0)] 1 6 && search 7 8 5 [(1, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_1_7 : (chk 7 8 [(3, 0)] 1 7 && search 7 8 5 [(1, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_1 : searchY 7 8 (search 7 8 5) [(3, 0)] 1 = false :=
  searchY8 7 _ _ _ p78_3_0_1_0 p78_3_0_1_1 p78_3_0_1_2 p78_3_0_1_3 p78_3_0_1_4 p78_3_0_1_5 p78_3_0_1_6 p78_3_0_1_7
theorem p78_3_0_2_0 : (chk 7 8 [(3, 0)] 2 0 && search 7 8 5 [(2, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_1 : (chk 7 8 [(3, 0)] 2 1 && search 7 8 5 [(2, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_2 : (chk 7 8 [(3, 0)] 2 2 && search 7 8 5 [(2, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_3 : (chk 7 8 [(3, 0)] 2 3 && search 7 8 5 [(2, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_4 : (chk 7 8 [(3, 0)] 2 4 && search 7 8 5 [(2, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_5 : (chk 7 8 [(3, 0)] 2 5 && search 7 8 5 [(2, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_6 : (chk 7 8 [(3, 0)] 2 6 && search 7 8 5 [(2, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_2_7 : (chk 7 8 [(3, 0)] 2 7 && search 7 8 5 [(2, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_2 : searchY 7 8 (search 7 8 5) [(3, 0)] 2 = false :=
  searchY8 7 _ _ _ p78_3_0_2_0 p78_3_0_2_1 p78_3_0_2_2 p78_3_0_2_3 p78_3_0_2_4 p78_3_0_2_5 p78_3_0_2_6 p78_3_0_2_7
theorem p78_3_0_3_0 : (chk 7 8 [(3, 0)] 3 0 && search 7 8 5 [(3, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_1 : (chk 7 8 [(3, 0)] 3 1 && search 7 8 5 [(3, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_2 : (chk 7 8 [(3, 0)] 3 2 && search 7 8 5 [(3, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_3 : (chk 7 8 [(3, 0)] 3 3 && search 7 8 5 [(3, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_4 : (chk 7 8 [(3, 0)] 3 4 && search 7 8 5 [(3, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_5 : (chk 7 8 [(3, 0)] 3 5 && search 7 8 5 [(3, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_6 : (chk 7 8 [(3, 0)] 3 6 && search 7 8 5 [(3, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_3_7 : (chk 7 8 [(3, 0)] 3 7 && search 7 8 5 [(3, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_3 : searchY 7 8 (search 7 8 5) [(3, 0)] 3 = false :=
  searchY8 7 _ _ _ p78_3_0_3_0 p78_3_0_3_1 p78_3_0_3_2 p78_3_0_3_3 p78_3_0_3_4 p78_3_0_3_5 p78_3_0_3_6 p78_3_0_3_7
theorem p78_3_0_4_0 : (chk 7 8 [(3, 0)] 4 0 && search 7 8 5 [(4, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_1 : (chk 7 8 [(3, 0)] 4 1 && search 7 8 5 [(4, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_2 : (chk 7 8 [(3, 0)] 4 2 && search 7 8 5 [(4, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_3 : (chk 7 8 [(3, 0)] 4 3 && search 7 8 5 [(4, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_4 : (chk 7 8 [(3, 0)] 4 4 && search 7 8 5 [(4, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_5 : (chk 7 8 [(3, 0)] 4 5 && search 7 8 5 [(4, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_6 : (chk 7 8 [(3, 0)] 4 6 && search 7 8 5 [(4, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_4_7 : (chk 7 8 [(3, 0)] 4 7 && search 7 8 5 [(4, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_4 : searchY 7 8 (search 7 8 5) [(3, 0)] 4 = false :=
  searchY8 7 _ _ _ p78_3_0_4_0 p78_3_0_4_1 p78_3_0_4_2 p78_3_0_4_3 p78_3_0_4_4 p78_3_0_4_5 p78_3_0_4_6 p78_3_0_4_7
theorem p78_3_0_5_0 : (chk 7 8 [(3, 0)] 5 0 && search 7 8 5 [(5, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_1 : (chk 7 8 [(3, 0)] 5 1 && search 7 8 5 [(5, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_2 : (chk 7 8 [(3, 0)] 5 2 && search 7 8 5 [(5, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_3 : (chk 7 8 [(3, 0)] 5 3 && search 7 8 5 [(5, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_4 : (chk 7 8 [(3, 0)] 5 4 && search 7 8 5 [(5, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_5 : (chk 7 8 [(3, 0)] 5 5 && search 7 8 5 [(5, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_6 : (chk 7 8 [(3, 0)] 5 6 && search 7 8 5 [(5, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_5_7 : (chk 7 8 [(3, 0)] 5 7 && search 7 8 5 [(5, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_5 : searchY 7 8 (search 7 8 5) [(3, 0)] 5 = false :=
  searchY8 7 _ _ _ p78_3_0_5_0 p78_3_0_5_1 p78_3_0_5_2 p78_3_0_5_3 p78_3_0_5_4 p78_3_0_5_5 p78_3_0_5_6 p78_3_0_5_7
theorem p78_3_0_6_0 : (chk 7 8 [(3, 0)] 6 0 && search 7 8 5 [(6, 0), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_1 : (chk 7 8 [(3, 0)] 6 1 && search 7 8 5 [(6, 1), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_2 : (chk 7 8 [(3, 0)] 6 2 && search 7 8 5 [(6, 2), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_3 : (chk 7 8 [(3, 0)] 6 3 && search 7 8 5 [(6, 3), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_4 : (chk 7 8 [(3, 0)] 6 4 && search 7 8 5 [(6, 4), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_5 : (chk 7 8 [(3, 0)] 6 5 && search 7 8 5 [(6, 5), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_6 : (chk 7 8 [(3, 0)] 6 6 && search 7 8 5 [(6, 6), (3, 0)]) = false := by decide +kernel
theorem p78_3_0_6_7 : (chk 7 8 [(3, 0)] 6 7 && search 7 8 5 [(6, 7), (3, 0)]) = false := by decide +kernel
theorem c78_3_0_6 : searchY 7 8 (search 7 8 5) [(3, 0)] 6 = false :=
  searchY8 7 _ _ _ p78_3_0_6_0 p78_3_0_6_1 p78_3_0_6_2 p78_3_0_6_3 p78_3_0_6_4 p78_3_0_6_5 p78_3_0_6_6 p78_3_0_6_7
theorem p78_3_1_0_0 : (chk 7 8 [(3, 1)] 0 0 && search 7 8 5 [(0, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_1 : (chk 7 8 [(3, 1)] 0 1 && search 7 8 5 [(0, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_2 : (chk 7 8 [(3, 1)] 0 2 && search 7 8 5 [(0, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_3 : (chk 7 8 [(3, 1)] 0 3 && search 7 8 5 [(0, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_4 : (chk 7 8 [(3, 1)] 0 4 && search 7 8 5 [(0, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_5 : (chk 7 8 [(3, 1)] 0 5 && search 7 8 5 [(0, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_6 : (chk 7 8 [(3, 1)] 0 6 && search 7 8 5 [(0, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_0_7 : (chk 7 8 [(3, 1)] 0 7 && search 7 8 5 [(0, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_0 : searchY 7 8 (search 7 8 5) [(3, 1)] 0 = false :=
  searchY8 7 _ _ _ p78_3_1_0_0 p78_3_1_0_1 p78_3_1_0_2 p78_3_1_0_3 p78_3_1_0_4 p78_3_1_0_5 p78_3_1_0_6 p78_3_1_0_7
theorem p78_3_1_1_0 : (chk 7 8 [(3, 1)] 1 0 && search 7 8 5 [(1, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_1 : (chk 7 8 [(3, 1)] 1 1 && search 7 8 5 [(1, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_2 : (chk 7 8 [(3, 1)] 1 2 && search 7 8 5 [(1, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_3 : (chk 7 8 [(3, 1)] 1 3 && search 7 8 5 [(1, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_4 : (chk 7 8 [(3, 1)] 1 4 && search 7 8 5 [(1, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_5 : (chk 7 8 [(3, 1)] 1 5 && search 7 8 5 [(1, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_6 : (chk 7 8 [(3, 1)] 1 6 && search 7 8 5 [(1, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_1_7 : (chk 7 8 [(3, 1)] 1 7 && search 7 8 5 [(1, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_1 : searchY 7 8 (search 7 8 5) [(3, 1)] 1 = false :=
  searchY8 7 _ _ _ p78_3_1_1_0 p78_3_1_1_1 p78_3_1_1_2 p78_3_1_1_3 p78_3_1_1_4 p78_3_1_1_5 p78_3_1_1_6 p78_3_1_1_7
theorem p78_3_1_2_0 : (chk 7 8 [(3, 1)] 2 0 && search 7 8 5 [(2, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_1 : (chk 7 8 [(3, 1)] 2 1 && search 7 8 5 [(2, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_2 : (chk 7 8 [(3, 1)] 2 2 && search 7 8 5 [(2, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_3 : (chk 7 8 [(3, 1)] 2 3 && search 7 8 5 [(2, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_4 : (chk 7 8 [(3, 1)] 2 4 && search 7 8 5 [(2, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_5 : (chk 7 8 [(3, 1)] 2 5 && search 7 8 5 [(2, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_6 : (chk 7 8 [(3, 1)] 2 6 && search 7 8 5 [(2, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_2_7 : (chk 7 8 [(3, 1)] 2 7 && search 7 8 5 [(2, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_2 : searchY 7 8 (search 7 8 5) [(3, 1)] 2 = false :=
  searchY8 7 _ _ _ p78_3_1_2_0 p78_3_1_2_1 p78_3_1_2_2 p78_3_1_2_3 p78_3_1_2_4 p78_3_1_2_5 p78_3_1_2_6 p78_3_1_2_7
theorem p78_3_1_3_0 : (chk 7 8 [(3, 1)] 3 0 && search 7 8 5 [(3, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_1 : (chk 7 8 [(3, 1)] 3 1 && search 7 8 5 [(3, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_2 : (chk 7 8 [(3, 1)] 3 2 && search 7 8 5 [(3, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_3 : (chk 7 8 [(3, 1)] 3 3 && search 7 8 5 [(3, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_4 : (chk 7 8 [(3, 1)] 3 4 && search 7 8 5 [(3, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_5 : (chk 7 8 [(3, 1)] 3 5 && search 7 8 5 [(3, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_6 : (chk 7 8 [(3, 1)] 3 6 && search 7 8 5 [(3, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_3_7 : (chk 7 8 [(3, 1)] 3 7 && search 7 8 5 [(3, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_3 : searchY 7 8 (search 7 8 5) [(3, 1)] 3 = false :=
  searchY8 7 _ _ _ p78_3_1_3_0 p78_3_1_3_1 p78_3_1_3_2 p78_3_1_3_3 p78_3_1_3_4 p78_3_1_3_5 p78_3_1_3_6 p78_3_1_3_7
theorem p78_3_1_4_0 : (chk 7 8 [(3, 1)] 4 0 && search 7 8 5 [(4, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_1 : (chk 7 8 [(3, 1)] 4 1 && search 7 8 5 [(4, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_2 : (chk 7 8 [(3, 1)] 4 2 && search 7 8 5 [(4, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_3 : (chk 7 8 [(3, 1)] 4 3 && search 7 8 5 [(4, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_4 : (chk 7 8 [(3, 1)] 4 4 && search 7 8 5 [(4, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_5 : (chk 7 8 [(3, 1)] 4 5 && search 7 8 5 [(4, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_6 : (chk 7 8 [(3, 1)] 4 6 && search 7 8 5 [(4, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_4_7 : (chk 7 8 [(3, 1)] 4 7 && search 7 8 5 [(4, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_4 : searchY 7 8 (search 7 8 5) [(3, 1)] 4 = false :=
  searchY8 7 _ _ _ p78_3_1_4_0 p78_3_1_4_1 p78_3_1_4_2 p78_3_1_4_3 p78_3_1_4_4 p78_3_1_4_5 p78_3_1_4_6 p78_3_1_4_7
theorem p78_3_1_5_0 : (chk 7 8 [(3, 1)] 5 0 && search 7 8 5 [(5, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_1 : (chk 7 8 [(3, 1)] 5 1 && search 7 8 5 [(5, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_2 : (chk 7 8 [(3, 1)] 5 2 && search 7 8 5 [(5, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_3 : (chk 7 8 [(3, 1)] 5 3 && search 7 8 5 [(5, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_4 : (chk 7 8 [(3, 1)] 5 4 && search 7 8 5 [(5, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_5 : (chk 7 8 [(3, 1)] 5 5 && search 7 8 5 [(5, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_6 : (chk 7 8 [(3, 1)] 5 6 && search 7 8 5 [(5, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_5_7 : (chk 7 8 [(3, 1)] 5 7 && search 7 8 5 [(5, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_5 : searchY 7 8 (search 7 8 5) [(3, 1)] 5 = false :=
  searchY8 7 _ _ _ p78_3_1_5_0 p78_3_1_5_1 p78_3_1_5_2 p78_3_1_5_3 p78_3_1_5_4 p78_3_1_5_5 p78_3_1_5_6 p78_3_1_5_7
theorem p78_3_1_6_0 : (chk 7 8 [(3, 1)] 6 0 && search 7 8 5 [(6, 0), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_1 : (chk 7 8 [(3, 1)] 6 1 && search 7 8 5 [(6, 1), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_2 : (chk 7 8 [(3, 1)] 6 2 && search 7 8 5 [(6, 2), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_3 : (chk 7 8 [(3, 1)] 6 3 && search 7 8 5 [(6, 3), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_4 : (chk 7 8 [(3, 1)] 6 4 && search 7 8 5 [(6, 4), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_5 : (chk 7 8 [(3, 1)] 6 5 && search 7 8 5 [(6, 5), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_6 : (chk 7 8 [(3, 1)] 6 6 && search 7 8 5 [(6, 6), (3, 1)]) = false := by decide +kernel
theorem p78_3_1_6_7 : (chk 7 8 [(3, 1)] 6 7 && search 7 8 5 [(6, 7), (3, 1)]) = false := by decide +kernel
theorem c78_3_1_6 : searchY 7 8 (search 7 8 5) [(3, 1)] 6 = false :=
  searchY8 7 _ _ _ p78_3_1_6_0 p78_3_1_6_1 p78_3_1_6_2 p78_3_1_6_3 p78_3_1_6_4 p78_3_1_6_5 p78_3_1_6_6 p78_3_1_6_7
theorem p78_3_2_0_0 : (chk 7 8 [(3, 2)] 0 0 && search 7 8 5 [(0, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_1 : (chk 7 8 [(3, 2)] 0 1 && search 7 8 5 [(0, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_2 : (chk 7 8 [(3, 2)] 0 2 && search 7 8 5 [(0, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_3 : (chk 7 8 [(3, 2)] 0 3 && search 7 8 5 [(0, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_4 : (chk 7 8 [(3, 2)] 0 4 && search 7 8 5 [(0, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_5 : (chk 7 8 [(3, 2)] 0 5 && search 7 8 5 [(0, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_6 : (chk 7 8 [(3, 2)] 0 6 && search 7 8 5 [(0, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_0_7 : (chk 7 8 [(3, 2)] 0 7 && search 7 8 5 [(0, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_0 : searchY 7 8 (search 7 8 5) [(3, 2)] 0 = false :=
  searchY8 7 _ _ _ p78_3_2_0_0 p78_3_2_0_1 p78_3_2_0_2 p78_3_2_0_3 p78_3_2_0_4 p78_3_2_0_5 p78_3_2_0_6 p78_3_2_0_7
theorem p78_3_2_1_0 : (chk 7 8 [(3, 2)] 1 0 && search 7 8 5 [(1, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_1 : (chk 7 8 [(3, 2)] 1 1 && search 7 8 5 [(1, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_2 : (chk 7 8 [(3, 2)] 1 2 && search 7 8 5 [(1, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_3 : (chk 7 8 [(3, 2)] 1 3 && search 7 8 5 [(1, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_4 : (chk 7 8 [(3, 2)] 1 4 && search 7 8 5 [(1, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_5 : (chk 7 8 [(3, 2)] 1 5 && search 7 8 5 [(1, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_6 : (chk 7 8 [(3, 2)] 1 6 && search 7 8 5 [(1, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_1_7 : (chk 7 8 [(3, 2)] 1 7 && search 7 8 5 [(1, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_1 : searchY 7 8 (search 7 8 5) [(3, 2)] 1 = false :=
  searchY8 7 _ _ _ p78_3_2_1_0 p78_3_2_1_1 p78_3_2_1_2 p78_3_2_1_3 p78_3_2_1_4 p78_3_2_1_5 p78_3_2_1_6 p78_3_2_1_7
theorem p78_3_2_2_0 : (chk 7 8 [(3, 2)] 2 0 && search 7 8 5 [(2, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_1 : (chk 7 8 [(3, 2)] 2 1 && search 7 8 5 [(2, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_2 : (chk 7 8 [(3, 2)] 2 2 && search 7 8 5 [(2, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_3 : (chk 7 8 [(3, 2)] 2 3 && search 7 8 5 [(2, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_4 : (chk 7 8 [(3, 2)] 2 4 && search 7 8 5 [(2, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_5 : (chk 7 8 [(3, 2)] 2 5 && search 7 8 5 [(2, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_6 : (chk 7 8 [(3, 2)] 2 6 && search 7 8 5 [(2, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_2_7 : (chk 7 8 [(3, 2)] 2 7 && search 7 8 5 [(2, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_2 : searchY 7 8 (search 7 8 5) [(3, 2)] 2 = false :=
  searchY8 7 _ _ _ p78_3_2_2_0 p78_3_2_2_1 p78_3_2_2_2 p78_3_2_2_3 p78_3_2_2_4 p78_3_2_2_5 p78_3_2_2_6 p78_3_2_2_7
theorem p78_3_2_3_0 : (chk 7 8 [(3, 2)] 3 0 && search 7 8 5 [(3, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_1 : (chk 7 8 [(3, 2)] 3 1 && search 7 8 5 [(3, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_2 : (chk 7 8 [(3, 2)] 3 2 && search 7 8 5 [(3, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_3 : (chk 7 8 [(3, 2)] 3 3 && search 7 8 5 [(3, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_4 : (chk 7 8 [(3, 2)] 3 4 && search 7 8 5 [(3, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_5 : (chk 7 8 [(3, 2)] 3 5 && search 7 8 5 [(3, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_6 : (chk 7 8 [(3, 2)] 3 6 && search 7 8 5 [(3, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_3_7 : (chk 7 8 [(3, 2)] 3 7 && search 7 8 5 [(3, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_3 : searchY 7 8 (search 7 8 5) [(3, 2)] 3 = false :=
  searchY8 7 _ _ _ p78_3_2_3_0 p78_3_2_3_1 p78_3_2_3_2 p78_3_2_3_3 p78_3_2_3_4 p78_3_2_3_5 p78_3_2_3_6 p78_3_2_3_7
theorem p78_3_2_4_0 : (chk 7 8 [(3, 2)] 4 0 && search 7 8 5 [(4, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_1 : (chk 7 8 [(3, 2)] 4 1 && search 7 8 5 [(4, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_2 : (chk 7 8 [(3, 2)] 4 2 && search 7 8 5 [(4, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_3 : (chk 7 8 [(3, 2)] 4 3 && search 7 8 5 [(4, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_4 : (chk 7 8 [(3, 2)] 4 4 && search 7 8 5 [(4, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_5 : (chk 7 8 [(3, 2)] 4 5 && search 7 8 5 [(4, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_6 : (chk 7 8 [(3, 2)] 4 6 && search 7 8 5 [(4, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_4_7 : (chk 7 8 [(3, 2)] 4 7 && search 7 8 5 [(4, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_4 : searchY 7 8 (search 7 8 5) [(3, 2)] 4 = false :=
  searchY8 7 _ _ _ p78_3_2_4_0 p78_3_2_4_1 p78_3_2_4_2 p78_3_2_4_3 p78_3_2_4_4 p78_3_2_4_5 p78_3_2_4_6 p78_3_2_4_7
theorem p78_3_2_5_0 : (chk 7 8 [(3, 2)] 5 0 && search 7 8 5 [(5, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_1 : (chk 7 8 [(3, 2)] 5 1 && search 7 8 5 [(5, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_2 : (chk 7 8 [(3, 2)] 5 2 && search 7 8 5 [(5, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_3 : (chk 7 8 [(3, 2)] 5 3 && search 7 8 5 [(5, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_4 : (chk 7 8 [(3, 2)] 5 4 && search 7 8 5 [(5, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_5 : (chk 7 8 [(3, 2)] 5 5 && search 7 8 5 [(5, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_6 : (chk 7 8 [(3, 2)] 5 6 && search 7 8 5 [(5, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_5_7 : (chk 7 8 [(3, 2)] 5 7 && search 7 8 5 [(5, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_5 : searchY 7 8 (search 7 8 5) [(3, 2)] 5 = false :=
  searchY8 7 _ _ _ p78_3_2_5_0 p78_3_2_5_1 p78_3_2_5_2 p78_3_2_5_3 p78_3_2_5_4 p78_3_2_5_5 p78_3_2_5_6 p78_3_2_5_7
theorem p78_3_2_6_0 : (chk 7 8 [(3, 2)] 6 0 && search 7 8 5 [(6, 0), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_1 : (chk 7 8 [(3, 2)] 6 1 && search 7 8 5 [(6, 1), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_2 : (chk 7 8 [(3, 2)] 6 2 && search 7 8 5 [(6, 2), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_3 : (chk 7 8 [(3, 2)] 6 3 && search 7 8 5 [(6, 3), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_4 : (chk 7 8 [(3, 2)] 6 4 && search 7 8 5 [(6, 4), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_5 : (chk 7 8 [(3, 2)] 6 5 && search 7 8 5 [(6, 5), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_6 : (chk 7 8 [(3, 2)] 6 6 && search 7 8 5 [(6, 6), (3, 2)]) = false := by decide +kernel
theorem p78_3_2_6_7 : (chk 7 8 [(3, 2)] 6 7 && search 7 8 5 [(6, 7), (3, 2)]) = false := by decide +kernel
theorem c78_3_2_6 : searchY 7 8 (search 7 8 5) [(3, 2)] 6 = false :=
  searchY8 7 _ _ _ p78_3_2_6_0 p78_3_2_6_1 p78_3_2_6_2 p78_3_2_6_3 p78_3_2_6_4 p78_3_2_6_5 p78_3_2_6_6 p78_3_2_6_7
theorem p78_3_3_0_0 : (chk 7 8 [(3, 3)] 0 0 && search 7 8 5 [(0, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_1 : (chk 7 8 [(3, 3)] 0 1 && search 7 8 5 [(0, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_2 : (chk 7 8 [(3, 3)] 0 2 && search 7 8 5 [(0, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_3 : (chk 7 8 [(3, 3)] 0 3 && search 7 8 5 [(0, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_4 : (chk 7 8 [(3, 3)] 0 4 && search 7 8 5 [(0, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_5 : (chk 7 8 [(3, 3)] 0 5 && search 7 8 5 [(0, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_6 : (chk 7 8 [(3, 3)] 0 6 && search 7 8 5 [(0, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_0_7 : (chk 7 8 [(3, 3)] 0 7 && search 7 8 5 [(0, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_0 : searchY 7 8 (search 7 8 5) [(3, 3)] 0 = false :=
  searchY8 7 _ _ _ p78_3_3_0_0 p78_3_3_0_1 p78_3_3_0_2 p78_3_3_0_3 p78_3_3_0_4 p78_3_3_0_5 p78_3_3_0_6 p78_3_3_0_7
theorem p78_3_3_1_0 : (chk 7 8 [(3, 3)] 1 0 && search 7 8 5 [(1, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_1 : (chk 7 8 [(3, 3)] 1 1 && search 7 8 5 [(1, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_2 : (chk 7 8 [(3, 3)] 1 2 && search 7 8 5 [(1, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_3 : (chk 7 8 [(3, 3)] 1 3 && search 7 8 5 [(1, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_4 : (chk 7 8 [(3, 3)] 1 4 && search 7 8 5 [(1, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_5 : (chk 7 8 [(3, 3)] 1 5 && search 7 8 5 [(1, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_6 : (chk 7 8 [(3, 3)] 1 6 && search 7 8 5 [(1, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_1_7 : (chk 7 8 [(3, 3)] 1 7 && search 7 8 5 [(1, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_1 : searchY 7 8 (search 7 8 5) [(3, 3)] 1 = false :=
  searchY8 7 _ _ _ p78_3_3_1_0 p78_3_3_1_1 p78_3_3_1_2 p78_3_3_1_3 p78_3_3_1_4 p78_3_3_1_5 p78_3_3_1_6 p78_3_3_1_7
theorem p78_3_3_2_0 : (chk 7 8 [(3, 3)] 2 0 && search 7 8 5 [(2, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_1 : (chk 7 8 [(3, 3)] 2 1 && search 7 8 5 [(2, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_2 : (chk 7 8 [(3, 3)] 2 2 && search 7 8 5 [(2, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_3 : (chk 7 8 [(3, 3)] 2 3 && search 7 8 5 [(2, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_4 : (chk 7 8 [(3, 3)] 2 4 && search 7 8 5 [(2, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_5 : (chk 7 8 [(3, 3)] 2 5 && search 7 8 5 [(2, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_6 : (chk 7 8 [(3, 3)] 2 6 && search 7 8 5 [(2, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_2_7 : (chk 7 8 [(3, 3)] 2 7 && search 7 8 5 [(2, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_2 : searchY 7 8 (search 7 8 5) [(3, 3)] 2 = false :=
  searchY8 7 _ _ _ p78_3_3_2_0 p78_3_3_2_1 p78_3_3_2_2 p78_3_3_2_3 p78_3_3_2_4 p78_3_3_2_5 p78_3_3_2_6 p78_3_3_2_7
theorem p78_3_3_3_0 : (chk 7 8 [(3, 3)] 3 0 && search 7 8 5 [(3, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_1 : (chk 7 8 [(3, 3)] 3 1 && search 7 8 5 [(3, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_2 : (chk 7 8 [(3, 3)] 3 2 && search 7 8 5 [(3, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_3 : (chk 7 8 [(3, 3)] 3 3 && search 7 8 5 [(3, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_4 : (chk 7 8 [(3, 3)] 3 4 && search 7 8 5 [(3, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_5 : (chk 7 8 [(3, 3)] 3 5 && search 7 8 5 [(3, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_6 : (chk 7 8 [(3, 3)] 3 6 && search 7 8 5 [(3, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_3_7 : (chk 7 8 [(3, 3)] 3 7 && search 7 8 5 [(3, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_3 : searchY 7 8 (search 7 8 5) [(3, 3)] 3 = false :=
  searchY8 7 _ _ _ p78_3_3_3_0 p78_3_3_3_1 p78_3_3_3_2 p78_3_3_3_3 p78_3_3_3_4 p78_3_3_3_5 p78_3_3_3_6 p78_3_3_3_7
theorem p78_3_3_4_0 : (chk 7 8 [(3, 3)] 4 0 && search 7 8 5 [(4, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_1 : (chk 7 8 [(3, 3)] 4 1 && search 7 8 5 [(4, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_2 : (chk 7 8 [(3, 3)] 4 2 && search 7 8 5 [(4, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_3 : (chk 7 8 [(3, 3)] 4 3 && search 7 8 5 [(4, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_4 : (chk 7 8 [(3, 3)] 4 4 && search 7 8 5 [(4, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_5 : (chk 7 8 [(3, 3)] 4 5 && search 7 8 5 [(4, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_6 : (chk 7 8 [(3, 3)] 4 6 && search 7 8 5 [(4, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_4_7 : (chk 7 8 [(3, 3)] 4 7 && search 7 8 5 [(4, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_4 : searchY 7 8 (search 7 8 5) [(3, 3)] 4 = false :=
  searchY8 7 _ _ _ p78_3_3_4_0 p78_3_3_4_1 p78_3_3_4_2 p78_3_3_4_3 p78_3_3_4_4 p78_3_3_4_5 p78_3_3_4_6 p78_3_3_4_7
theorem p78_3_3_5_0 : (chk 7 8 [(3, 3)] 5 0 && search 7 8 5 [(5, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_1 : (chk 7 8 [(3, 3)] 5 1 && search 7 8 5 [(5, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_2 : (chk 7 8 [(3, 3)] 5 2 && search 7 8 5 [(5, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_3 : (chk 7 8 [(3, 3)] 5 3 && search 7 8 5 [(5, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_4 : (chk 7 8 [(3, 3)] 5 4 && search 7 8 5 [(5, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_5 : (chk 7 8 [(3, 3)] 5 5 && search 7 8 5 [(5, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_6 : (chk 7 8 [(3, 3)] 5 6 && search 7 8 5 [(5, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_5_7 : (chk 7 8 [(3, 3)] 5 7 && search 7 8 5 [(5, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_5 : searchY 7 8 (search 7 8 5) [(3, 3)] 5 = false :=
  searchY8 7 _ _ _ p78_3_3_5_0 p78_3_3_5_1 p78_3_3_5_2 p78_3_3_5_3 p78_3_3_5_4 p78_3_3_5_5 p78_3_3_5_6 p78_3_3_5_7
theorem p78_3_3_6_0 : (chk 7 8 [(3, 3)] 6 0 && search 7 8 5 [(6, 0), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_1 : (chk 7 8 [(3, 3)] 6 1 && search 7 8 5 [(6, 1), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_2 : (chk 7 8 [(3, 3)] 6 2 && search 7 8 5 [(6, 2), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_3 : (chk 7 8 [(3, 3)] 6 3 && search 7 8 5 [(6, 3), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_4 : (chk 7 8 [(3, 3)] 6 4 && search 7 8 5 [(6, 4), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_5 : (chk 7 8 [(3, 3)] 6 5 && search 7 8 5 [(6, 5), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_6 : (chk 7 8 [(3, 3)] 6 6 && search 7 8 5 [(6, 6), (3, 3)]) = false := by decide +kernel
theorem p78_3_3_6_7 : (chk 7 8 [(3, 3)] 6 7 && search 7 8 5 [(6, 7), (3, 3)]) = false := by decide +kernel
theorem c78_3_3_6 : searchY 7 8 (search 7 8 5) [(3, 3)] 6 = false :=
  searchY8 7 _ _ _ p78_3_3_6_0 p78_3_3_6_1 p78_3_3_6_2 p78_3_3_6_3 p78_3_3_6_4 p78_3_3_6_5 p78_3_3_6_6 p78_3_3_6_7

theorem c78 : ∀ a b x : ℕ, 2 * a + 1 ≤ 7 → 2 * b + 1 ≤ 8 → x < 7 →
    searchY 7 8 (search 7 8 5) [(a, b)] x = false
  | 0, 0, 0, _, _, _ => c78_0_0_0
  | 0, 0, 1, _, _, _ => c78_0_0_1
  | 0, 0, 2, _, _, _ => c78_0_0_2
  | 0, 0, 3, _, _, _ => c78_0_0_3
  | 0, 0, 4, _, _, _ => c78_0_0_4
  | 0, 0, 5, _, _, _ => c78_0_0_5
  | 0, 0, 6, _, _, _ => c78_0_0_6
  | 0, 1, 0, _, _, _ => c78_0_1_0
  | 0, 1, 1, _, _, _ => c78_0_1_1
  | 0, 1, 2, _, _, _ => c78_0_1_2
  | 0, 1, 3, _, _, _ => c78_0_1_3
  | 0, 1, 4, _, _, _ => c78_0_1_4
  | 0, 1, 5, _, _, _ => c78_0_1_5
  | 0, 1, 6, _, _, _ => c78_0_1_6
  | 0, 2, 0, _, _, _ => c78_0_2_0
  | 0, 2, 1, _, _, _ => c78_0_2_1
  | 0, 2, 2, _, _, _ => c78_0_2_2
  | 0, 2, 3, _, _, _ => c78_0_2_3
  | 0, 2, 4, _, _, _ => c78_0_2_4
  | 0, 2, 5, _, _, _ => c78_0_2_5
  | 0, 2, 6, _, _, _ => c78_0_2_6
  | 0, 3, 0, _, _, _ => c78_0_3_0
  | 0, 3, 1, _, _, _ => c78_0_3_1
  | 0, 3, 2, _, _, _ => c78_0_3_2
  | 0, 3, 3, _, _, _ => c78_0_3_3
  | 0, 3, 4, _, _, _ => c78_0_3_4
  | 0, 3, 5, _, _, _ => c78_0_3_5
  | 0, 3, 6, _, _, _ => c78_0_3_6
  | 1, 0, 0, _, _, _ => c78_1_0_0
  | 1, 0, 1, _, _, _ => c78_1_0_1
  | 1, 0, 2, _, _, _ => c78_1_0_2
  | 1, 0, 3, _, _, _ => c78_1_0_3
  | 1, 0, 4, _, _, _ => c78_1_0_4
  | 1, 0, 5, _, _, _ => c78_1_0_5
  | 1, 0, 6, _, _, _ => c78_1_0_6
  | 1, 1, 0, _, _, _ => c78_1_1_0
  | 1, 1, 1, _, _, _ => c78_1_1_1
  | 1, 1, 2, _, _, _ => c78_1_1_2
  | 1, 1, 3, _, _, _ => c78_1_1_3
  | 1, 1, 4, _, _, _ => c78_1_1_4
  | 1, 1, 5, _, _, _ => c78_1_1_5
  | 1, 1, 6, _, _, _ => c78_1_1_6
  | 1, 2, 0, _, _, _ => c78_1_2_0
  | 1, 2, 1, _, _, _ => c78_1_2_1
  | 1, 2, 2, _, _, _ => c78_1_2_2
  | 1, 2, 3, _, _, _ => c78_1_2_3
  | 1, 2, 4, _, _, _ => c78_1_2_4
  | 1, 2, 5, _, _, _ => c78_1_2_5
  | 1, 2, 6, _, _, _ => c78_1_2_6
  | 1, 3, 0, _, _, _ => c78_1_3_0
  | 1, 3, 1, _, _, _ => c78_1_3_1
  | 1, 3, 2, _, _, _ => c78_1_3_2
  | 1, 3, 3, _, _, _ => c78_1_3_3
  | 1, 3, 4, _, _, _ => c78_1_3_4
  | 1, 3, 5, _, _, _ => c78_1_3_5
  | 1, 3, 6, _, _, _ => c78_1_3_6
  | 2, 0, 0, _, _, _ => c78_2_0_0
  | 2, 0, 1, _, _, _ => c78_2_0_1
  | 2, 0, 2, _, _, _ => c78_2_0_2
  | 2, 0, 3, _, _, _ => c78_2_0_3
  | 2, 0, 4, _, _, _ => c78_2_0_4
  | 2, 0, 5, _, _, _ => c78_2_0_5
  | 2, 0, 6, _, _, _ => c78_2_0_6
  | 2, 1, 0, _, _, _ => c78_2_1_0
  | 2, 1, 1, _, _, _ => c78_2_1_1
  | 2, 1, 2, _, _, _ => c78_2_1_2
  | 2, 1, 3, _, _, _ => c78_2_1_3
  | 2, 1, 4, _, _, _ => c78_2_1_4
  | 2, 1, 5, _, _, _ => c78_2_1_5
  | 2, 1, 6, _, _, _ => c78_2_1_6
  | 2, 2, 0, _, _, _ => c78_2_2_0
  | 2, 2, 1, _, _, _ => c78_2_2_1
  | 2, 2, 2, _, _, _ => c78_2_2_2
  | 2, 2, 3, _, _, _ => c78_2_2_3
  | 2, 2, 4, _, _, _ => c78_2_2_4
  | 2, 2, 5, _, _, _ => c78_2_2_5
  | 2, 2, 6, _, _, _ => c78_2_2_6
  | 2, 3, 0, _, _, _ => c78_2_3_0
  | 2, 3, 1, _, _, _ => c78_2_3_1
  | 2, 3, 2, _, _, _ => c78_2_3_2
  | 2, 3, 3, _, _, _ => c78_2_3_3
  | 2, 3, 4, _, _, _ => c78_2_3_4
  | 2, 3, 5, _, _, _ => c78_2_3_5
  | 2, 3, 6, _, _, _ => c78_2_3_6
  | 3, 0, 0, _, _, _ => c78_3_0_0
  | 3, 0, 1, _, _, _ => c78_3_0_1
  | 3, 0, 2, _, _, _ => c78_3_0_2
  | 3, 0, 3, _, _, _ => c78_3_0_3
  | 3, 0, 4, _, _, _ => c78_3_0_4
  | 3, 0, 5, _, _, _ => c78_3_0_5
  | 3, 0, 6, _, _, _ => c78_3_0_6
  | 3, 1, 0, _, _, _ => c78_3_1_0
  | 3, 1, 1, _, _, _ => c78_3_1_1
  | 3, 1, 2, _, _, _ => c78_3_1_2
  | 3, 1, 3, _, _, _ => c78_3_1_3
  | 3, 1, 4, _, _, _ => c78_3_1_4
  | 3, 1, 5, _, _, _ => c78_3_1_5
  | 3, 1, 6, _, _, _ => c78_3_1_6
  | 3, 2, 0, _, _, _ => c78_3_2_0
  | 3, 2, 1, _, _, _ => c78_3_2_1
  | 3, 2, 2, _, _, _ => c78_3_2_2
  | 3, 2, 3, _, _, _ => c78_3_2_3
  | 3, 2, 4, _, _, _ => c78_3_2_4
  | 3, 2, 5, _, _, _ => c78_3_2_5
  | 3, 2, 6, _, _, _ => c78_3_2_6
  | 3, 3, 0, _, _, _ => c78_3_3_0
  | 3, 3, 1, _, _, _ => c78_3_3_1
  | 3, 3, 2, _, _, _ => c78_3_3_2
  | 3, 3, 3, _, _, _ => c78_3_3_3
  | 3, 3, 4, _, _, _ => c78_3_3_4
  | 3, 3, 5, _, _, _ => c78_3_3_5
  | 3, 3, 6, _, _, _ => c78_3_3_6
  | a + 4, _, _, h, _, _ => absurd h (by omega)
  | _, b + 4, _, _, h, _ => absurd h (by omega)
  | _, _, x + 7, _, _, h => absurd h (by omega)

/-! ## Part 4. Main theorems -/

/-- **T2.** `B7` has no planar straight-line non-aligned drawing on the `7 × 8` grid
(7 columns, 8 rows). -/
theorem no_drawing_7x8 : ¬ ∃ pos : Fin 7 → Pt, IsDrawing adj 7 8 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨a, b, x, ha, hb, hx, hs⟩ := search_of_drawing hD
  rw [c78 a b x ha hb hx] at hs
  exact Bool.false_ne_true hs

/-- `B7` has no planar straight-line non-aligned drawing on the `8 × 7` grid
(8 columns, 7 rows). -/
theorem no_drawing_8x7 : ¬ ∃ pos : Fin 7 → Pt, IsDrawing adj 8 7 pos := by
  rintro ⟨pos, hD⟩
  exact no_drawing_7x8 ⟨_, hD.swap⟩

/-- A drawing on a grid is also a drawing on every larger grid. -/
lemma IsDrawing.mono {V : Type} {adj : V → V → Prop} {w h w' h' : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) (hw : w ≤ w') (hh : h ≤ h') : IsDrawing adj w' h' pos := by
  obtain ⟨h1, h2⟩ := hD
  refine ⟨fun v => ?_, h2⟩
  have := h1 v
  omega

/-- A drawing of a graph with 7 vertices needs at least 7 columns and 7 rows. -/
lemma seven_le {adj : Fin 7 → Fin 7 → Prop} {w h : ℕ} {pos : Fin 7 → Pt}
    (hD : IsDrawing adj w h pos) : 7 ≤ w ∧ 7 ≤ h := by
  obtain ⟨h1, h2, h3, -⟩ := hD
  constructor
  · have hinj : Function.Injective (fun v : Fin 7 => (⟨(pos v).1.toNat, by
        have := h1 v; omega⟩ : Fin w)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h2 u v hne; have := h1 u; have := h1 v
      omega
    simpa using Fintype.card_le_of_injective _ hinj
  · have hinj : Function.Injective (fun v : Fin 7 => (⟨(pos v).2.toNat, by
        have := h1 v; omega⟩ : Fin h)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h3 u v hne; have := h1 u; have := h1 v
      omega
    simpa using Fintype.card_le_of_injective _ hinj

/-- **Theorem 1 of the paper.** Every grid (`w` columns, `h` rows) on which `B7` has a planar
straight-line non-aligned drawing has at least `16 = 2·7 + 2` grid lines (`w + h ≥ 16`),
and `B7` has such a drawing on the `7 × 9` grid, which has 16 grid lines. In particular there
is no drawing on the `7 × 8` grid and none on the `8 × 7` grid. -/
theorem main_theorem :
    (¬ ∃ pos : Fin 7 → Pt, IsDrawing adj 7 8 pos) ∧
    (¬ ∃ pos : Fin 7 → Pt, IsDrawing adj 8 7 pos) ∧
    (∃ pos : Fin 7 → Pt, IsDrawing adj 7 9 pos) ∧
    (∀ (w h : ℕ) (pos : Fin 7 → Pt), IsDrawing adj w h pos → 16 ≤ w + h) := by
  refine ⟨no_drawing_7x8, no_drawing_8x7, ⟨fig2, fig2_isDrawing⟩, ?_⟩
  intro w h pos hD
  obtain ⟨hw, hh⟩ := seven_le hD
  by_contra hlt
  have hcase : (w = 7 ∧ h ≤ 8) ∨ (w = 8 ∧ h = 7) := by omega
  rcases hcase with ⟨rfl, h8⟩ | ⟨rfl, rfl⟩
  · exact no_drawing_7x8 ⟨pos, hD.mono le_rfl h8⟩
  · exact no_drawing_8x7 ⟨pos, hD⟩


/-! ## Part 5. Equivalence with the definition by real segments

The definition `IsDrawing` uses integer tests. Here we show that it agrees with the
definition that speaks about the closed segments `segment ℝ p q ⊆ ℝ × ℝ` of Mathlib. -/

/-- A point of the real plane. -/
abbrev RPt := ℝ × ℝ

/-- An integer point as a point of the real plane. -/
def toR (a : Pt) : RPt := ((a.1 : ℝ), (a.2 : ℝ))

/-- Planar straight-line non-aligned drawing, stated with real segments:

1. every vertex is a grid point; 2./3. no two vertices share a column / a row;
4. if a vertex lies on the closed segment of an edge, it is an end vertex of that edge;
5. if a point `z` of the plane lies on the closed segments of two distinct edges, then `z` is
   (the point of) a common end vertex of the two edges. -/
def IsDrawingGeom {V : Type} (adj : V → V → Prop) (w h : ℕ) (pos : V → Pt) : Prop :=
  (∀ v, 0 ≤ (pos v).1 ∧ (pos v).1 < w ∧ 0 ≤ (pos v).2 ∧ (pos v).2 < h) ∧
  (∀ u v, u ≠ v → (pos u).1 ≠ (pos v).1) ∧
  (∀ u v, u ≠ v → (pos u).2 ≠ (pos v).2) ∧
  (∀ u v t, adj u v → toR (pos t) ∈ segment ℝ (toR (pos u)) (toR (pos v)) → t = u ∨ t = v) ∧
  (∀ a b c d, adj a b → adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    ∀ z : RPt, z ∈ segment ℝ (toR (pos a)) (toR (pos b)) →
      z ∈ segment ℝ (toR (pos c)) (toR (pos d)) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = toR (pos v))

/-! ### Real versions of the integer predicates -/

def orientR (a b c : RPt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def OnSegR (a b p : RPt) : Prop :=
  orientR a b p = 0 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

def SegMeetR (a b c d : RPt) : Prop :=
  if orientR a b c = 0 ∧ orientR a b d = 0 then
    OnSegR a b c ∨ OnSegR a b d ∨ OnSegR c d a ∨ OnSegR c d b
  else
    orientR a b c * orientR a b d ≤ 0 ∧ orientR c d a * orientR c d b ≤ 0

def OverlapR (a b d : RPt) : Prop :=
  orientR a b d = 0 ∧ 0 < (b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)

lemma orientR_toR (a b c : Pt) : orientR (toR a) (toR b) (toR c) = ((orient a b c : ℤ) : ℝ) := by
  simp only [orientR, orient, toR]; push_cast; ring

lemma onSegR_toR (a b p : Pt) : OnSegR (toR a) (toR b) (toR p) ↔ OnSeg a b p := by
  unfold OnSegR OnSeg
  rw [orientR_toR]
  simp only [toR]
  norm_cast

lemma segMeetR_toR (a b c d : Pt) :
    SegMeetR (toR a) (toR b) (toR c) (toR d) ↔ SegMeet a b c d := by
  unfold SegMeetR SegMeet
  simp only [orientR_toR, onSegR_toR]
  norm_cast

lemma overlapR_toR (a b d : Pt) : OverlapR (toR a) (toR b) (toR d) ↔ Overlap a b d := by
  unfold OverlapR Overlap
  rw [orientR_toR]
  simp only [toR]
  norm_cast

/-! ### Real geometry -/

lemma mem_seg {a b z : RPt} : z ∈ segment ℝ a b ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.1 = a.1 + t * (b.1 - a.1) ∧ z.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp, by simp⟩
  · rintro ⟨t, h0, h1, e1, e2⟩
    exact ⟨t, ⟨h0, h1⟩, Prod.ext (by simp [e1]) (by simp [e2])⟩

lemma between (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- collinear and between in the `x`-coordinate implies on the segment -/
lemma mem_seg_of_collinear {a b p : RPt} (h : a.1 ≠ b.1) (ho : orientR a b p = 0)
    (h1 : min a.1 b.1 ≤ p.1) (h2 : p.1 ≤ max a.1 b.1) : p ∈ segment ℝ a b := by
  rw [mem_seg]
  unfold orientR at ho
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [min_eq_left hlt.le] at h1
      exact div_nonneg (by linarith) (by linarith)
    · rw [max_eq_left hlt.le] at h2
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [max_eq_right hlt.le] at h2
      exact (div_le_one (by linarith)).2 (by linarith)
    · rw [min_eq_right hlt.le] at h1
      exact (div_le_one_of_neg (by linarith)).2 (by linarith)
  · field_simp; ring
  · field_simp; linarith

lemma onSegR_iff {a b p : RPt} (h : a.1 ≠ b.1) : OnSegR a b p ↔ p ∈ segment ℝ a b := by
  constructor
  · rintro ⟨ho, h1, h2, -, -⟩
    exact mem_seg_of_collinear h ho h1 h2
  · rw [mem_seg]
    rintro ⟨t, h0, h1, e1, e2⟩
    refine ⟨by unfold orientR; rw [e1, e2]; ring, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact (between _ _ t h0 h1).1
    · rw [e1]; exact (between _ _ t h0 h1).2
    · rw [e2]; exact (between _ _ t h0 h1).1
    · rw [e2]; exact (between _ _ t h0 h1).2

lemma conv_pos {u v t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (1 - t) * u + t * v := by
  rcases h0.eq_or_lt with rfl | ht
  · simpa using hu
  · have := mul_pos ht hv
    have := mul_nonneg (sub_nonneg.2 h1) hu.le
    linarith

lemma conv_zero {u v t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e : (1 - t) * u + t * v = 0) :
    u * v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rcases mul_pos_iff.1 hpos with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have := conv_pos h0 h1 hu hv
    linarith
  · have := conv_pos h0 h1 (neg_pos.2 hu) (neg_pos.2 hv)
    linarith

lemma frac_mem {u v : ℝ} (h : u * v ≤ 0) (hne : u - v ≠ 0) :
    0 ≤ u / (u - v) ∧ u / (u - v) ≤ 1 := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hu : u ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_pos hc (by linarith : 0 < v)
      linarith
    have hv : 0 ≤ v := by
      by_contra hc; push Not at hc
      have := mul_pos_of_neg_of_neg (by linarith : u < 0) hc
      linarith
    exact ⟨div_nonneg_of_nonpos hu hneg.le, (div_le_one_of_neg hneg).2 (by linarith)⟩
  · have hu : 0 ≤ u := by
      by_contra hc; push Not at hc
      have := mul_pos_of_neg_of_neg hc (by linarith : v < 0)
      linarith
    have hv : v ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_pos (by linarith : 0 < u) hc
      linarith
    exact ⟨div_nonneg hu hpos.le, (div_le_one hpos).2 (by linarith)⟩

lemma segMeetR_iff {a b c d : RPt} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) :
    SegMeetR a b c d ↔ ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ c d := by
  have hrel : orientR c d a - orientR c d b = -(orientR a b c - orientR a b d) := by
    unfold orientR; ring
  constructor
  · unfold SegMeetR
    split_ifs with hc
    · rintro (h | h | h | h)
      · exact ⟨c, (onSegR_iff hab).1 h, left_mem_segment ℝ c d⟩
      · exact ⟨d, (onSegR_iff hab).1 h, right_mem_segment ℝ c d⟩
      · exact ⟨a, left_mem_segment ℝ a b, (onSegR_iff hcd).1 h⟩
      · exact ⟨b, right_mem_segment ℝ a b, (onSegR_iff hcd).1 h⟩
    · rintro ⟨h12, h34⟩
      have hD : orientR a b c - orientR a b d ≠ 0 := by
        intro h0
        have e : orientR a b c = orientR a b d := by linarith
        apply hc
        rw [← e] at h12 ⊢
        have : orientR a b c = 0 := by nlinarith [mul_self_nonneg (orientR a b c)]
        exact ⟨this, this⟩
      have hD' : orientR c d a - orientR c d b ≠ 0 := by rw [hrel]; exact neg_ne_zero.2 hD
      obtain ⟨t0, t1⟩ := frac_mem h12 hD
      obtain ⟨s0, s1⟩ := frac_mem h34 hD'
      have ht : orientR a b c / (orientR a b c - orientR a b d) *
          (orientR a b c - orientR a b d) = orientR a b c := div_mul_cancel₀ _ hD
      have hs : orientR c d a / (orientR c d a - orientR c d b) *
          (orientR a b c - orientR a b d) = - orientR c d a := by
        have := div_mul_cancel₀ (orientR c d a) hD'
        rw [hrel] at this ⊢
        linarith
      have c1 : (orientR a b c - orientR a b d) * c.1 + orientR a b c * (d.1 - c.1) =
          (orientR a b c - orientR a b d) * a.1 - orientR c d a * (b.1 - a.1) := by
        unfold orientR; ring
      have c2 : (orientR a b c - orientR a b d) * c.2 + orientR a b c * (d.2 - c.2) =
          (orientR a b c - orientR a b d) * a.2 - orientR c d a * (b.2 - a.2) := by
        unfold orientR; ring
      refine ⟨(c.1 + orientR a b c / (orientR a b c - orientR a b d) * (d.1 - c.1),
        c.2 + orientR a b c / (orientR a b c - orientR a b d) * (d.2 - c.2)), ?_, ?_⟩
      · rw [mem_seg]
        refine ⟨_, s0, s1, ?_, ?_⟩
        · apply mul_left_cancel₀ hD
          linear_combination (d.1 - c.1) * ht - (b.1 - a.1) * hs + c1
        · apply mul_left_cancel₀ hD
          linear_combination (d.2 - c.2) * ht - (b.2 - a.2) * hs + c2
      · rw [mem_seg]
        exact ⟨_, t0, t1, rfl, rfl⟩
  · rintro ⟨z, hz1, hz2⟩
    rw [mem_seg] at hz1 hz2
    obtain ⟨s, s0, s1, es1, es2⟩ := hz1
    obtain ⟨t, t0, t1, et1, et2⟩ := hz2
    have E1 : c.1 + t * (d.1 - c.1) = a.1 + s * (b.1 - a.1) := by rw [← et1, es1]
    have E2 : c.2 + t * (d.2 - c.2) = a.2 + s * (b.2 - a.2) := by rw [← et2, es2]
    have e1 : (1 - t) * orientR a b c + t * orientR a b d = 0 := by
      unfold orientR
      linear_combination (b.1 - a.1) * E2 - (b.2 - a.2) * E1
    have e2 : (1 - s) * orientR c d a + s * orientR c d b = 0 := by
      unfold orientR
      linear_combination -(d.1 - c.1) * E2 + (d.2 - c.2) * E1
    unfold SegMeetR
    split_ifs with hc
    · have jac : (b.1 - a.1) * orientR c d a =
          (c.1 - a.1) * orientR a b d - (d.1 - a.1) * orientR a b c := by
        unfold orientR; ring
      have o3 : orientR c d a = 0 := by
        rw [hc.1, hc.2] at jac
        have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
        have : (b.1 - a.1) * orientR c d a = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hne
      have o4 : orientR c d b = 0 := by
        have := hrel; rw [hc.1, hc.2, o3] at this; linarith
      have zab := between a.1 b.1 s s0 s1
      have zcd := between c.1 d.1 t t0 t1
      rw [← es1] at zab
      rw [← et1] at zcd
      rcases le_total (min a.1 b.1) (min c.1 d.1) with h | h
      · have hlo : min c.1 d.1 ≤ max a.1 b.1 := le_trans zcd.1 zab.2
        rcases min_choice c.1 d.1 with hm | hm
        · rw [hm] at h hlo
          exact Or.inl ((onSegR_iff hab).2 (mem_seg_of_collinear hab hc.1 h hlo))
        · rw [hm] at h hlo
          exact Or.inr (Or.inl ((onSegR_iff hab).2 (mem_seg_of_collinear hab hc.2 h hlo)))
      · have hlo : min a.1 b.1 ≤ max c.1 d.1 := le_trans zab.1 zcd.2
        rcases min_choice a.1 b.1 with hm | hm
        · rw [hm] at h hlo
          exact Or.inr (Or.inr (Or.inl ((onSegR_iff hcd).2 (mem_seg_of_collinear hcd o3 h hlo))))
        · rw [hm] at h hlo
          exact Or.inr (Or.inr (Or.inr ((onSegR_iff hcd).2 (mem_seg_of_collinear hcd o4 h hlo))))
    · exact ⟨conv_zero t0 t1 e1, conv_zero s0 s1 e2⟩

lemma overlapR_iff {a b d : RPt} (hab : a.1 ≠ b.1) (had : a.1 ≠ d.1) :
    OverlapR a b d ↔ ∃ z, z ≠ a ∧ z ∈ segment ℝ a b ∧ z ∈ segment ℝ a d := by
  constructor
  · rintro ⟨ho, hdot⟩
    have ho' : orientR a d b = 0 := by
      have : orientR a d b = - orientR a b d := by unfold orientR; ring
      rw [this, ho, neg_zero]
    have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hB : 0 < (b.1 - a.1) * (b.1 - a.1) := mul_self_pos.2 hne
    have hN : 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) := by
      have := mul_self_nonneg (b.2 - a.2); linarith
    have key : (b.1 - a.1) * (b.1 - a.1) *
        ((b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)) =
        ((b.1 - a.1) * (d.1 - a.1)) *
          ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) +
        (b.1 - a.1) * (b.2 - a.2) * orientR a b d := by
      unfold orientR; ring
    rw [ho, mul_zero, add_zero] at key
    have hP : 0 < (b.1 - a.1) * (d.1 - a.1) := by
      by_contra hc; push Not at hc
      have h1 := mul_pos hB hdot
      have h2 := mul_nonpos_of_nonpos_of_nonneg hc hN.le
      linarith
    have hbd : b ≠ a := fun h => hab (by rw [h])
    have hda : d ≠ a := fun h => had (by rw [h])
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hd : a.1 < d.1 := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hlt.le) (sub_nonpos.2 hc)
        linarith
      rcases le_total d.1 b.1 with h | h
      · refine ⟨d, hda, mem_seg_of_collinear hab ho ?_ ?_, right_mem_segment ℝ a d⟩
        · rw [min_eq_left hlt.le]; exact hd.le
        · rw [max_eq_right hlt.le]; exact h
      · refine ⟨b, hbd, right_mem_segment ℝ a b, mem_seg_of_collinear had ho' ?_ ?_⟩
        · rw [min_eq_left hd.le]; exact hlt.le
        · rw [max_eq_right hd.le]; exact h
    · have hd : d.1 < a.1 := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) (sub_nonneg.2 hc)
        linarith
      rcases le_total d.1 b.1 with h | h
      · refine ⟨b, hbd, right_mem_segment ℝ a b, mem_seg_of_collinear had ho' ?_ ?_⟩
        · rw [min_eq_right hd.le]; exact h
        · rw [max_eq_left hd.le]; exact hlt.le
      · refine ⟨d, hda, mem_seg_of_collinear hab ho ?_ ?_, right_mem_segment ℝ a d⟩
        · rw [min_eq_right hlt.le]; exact h
        · rw [max_eq_left hlt.le]; exact hd.le
  · rintro ⟨z, hza, hz1, hz2⟩
    rw [mem_seg] at hz1 hz2
    obtain ⟨s, s0, s1, es1, es2⟩ := hz1
    obtain ⟨t, t0, t1, et1, et2⟩ := hz2
    have E1 : s * (b.1 - a.1) = t * (d.1 - a.1) := by linarith
    have E2 : s * (b.2 - a.2) = t * (d.2 - a.2) := by linarith
    have hs : 0 < s := by
      rcases s0.eq_or_lt with rfl | h
      · exact absurd (Prod.ext (by rw [es1]; ring) (by rw [es2]; ring)) hza
      · exact h
    have ht : 0 < t := by
      rcases t0.eq_or_lt with rfl | h
      · exact absurd (Prod.ext (by rw [et1]; ring) (by rw [et2]; ring)) hza
      · exact h
    have hne : d.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm had)
    have hM : 0 < (d.1 - a.1) * (d.1 - a.1) + (d.2 - a.2) * (d.2 - a.2) := by
      have := mul_self_pos.2 hne
      have := mul_self_nonneg (d.2 - a.2); linarith
    have eo : s * orientR a b d = 0 := by
      unfold orientR
      linear_combination (d.2 - a.2) * E1 - (d.1 - a.1) * E2
    have ed : s * ((b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)) =
        t * ((d.1 - a.1) * (d.1 - a.1) + (d.2 - a.2) * (d.2 - a.2)) := by
      linear_combination (d.1 - a.1) * E1 + (d.2 - a.2) * E2
    refine ⟨(mul_eq_zero.1 eo).resolve_left hs.ne', ?_⟩
    by_contra hc; push Not at hc
    have h1 := mul_pos ht hM
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs.le hc
    linarith

/-! ### The two definitions agree -/

lemma toR_fst_ne {a b : Pt} (h : a.1 ≠ b.1) : (toR a).1 ≠ (toR b).1 := by
  simp only [toR]; exact_mod_cast h

lemma toR_injective : Function.Injective toR := by
  intro a b h
  simp only [toR, Prod.mk.injEq] at h
  exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)

/-- For a loopless symmetric adjacency relation, the integer definition `IsDrawing` and the
definition `IsDrawingGeom` by real segments are equivalent. -/
theorem isDrawing_iff_geom {V : Type} {adj : V → V → Prop} (hirr : ∀ v, ¬ adj v v)
    (hsymm : ∀ u v, adj u v → adj v u) (w h : ℕ) (pos : V → Pt) :
    IsDrawing adj w h pos ↔ IsDrawingGeom adj w h pos := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hne : ∀ u v, adj u v → (toR (pos u)).1 ≠ (toR (pos v)).1 := fun u v e =>
      toR_fst_ne (h2 u v (fun huv => hirr v (huv ▸ e)))
    -- two edges `ab`, `ad` at a common vertex `a` meet only in `a`
    have star : ∀ a b d, adj a b → adj a d → b ≠ d → ∀ z : RPt,
        z ∈ segment ℝ (toR (pos a)) (toR (pos b)) →
        z ∈ segment ℝ (toR (pos a)) (toR (pos d)) → z = toR (pos a) := by
      intro a b d e f n z hz1 hz2
      by_contra hza
      exact h6 a b d e f n ((overlapR_toR _ _ _).1
        ((overlapR_iff (hne a b e) (hne a d f)).2 ⟨z, hza, hz1, hz2⟩))
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro u v t e hmem
      by_contra hc
      push Not at hc
      exact h4 u v t e hc.1 hc.2 ((onSegR_toR _ _ _).1 ((onSegR_iff (hne u v e)).2 hmem))
    · intro a b c d e f hdist z hz1 hz2
      by_cases hac : a = c
      · subst hac
        have hbd : b ≠ d := fun hbd => hdist (Or.inl ⟨rfl, hbd⟩)
        exact ⟨a, Or.inl rfl, Or.inl rfl, star a b d e f hbd z hz1 hz2⟩
      by_cases had : a = d
      · subst had
        have hbc : b ≠ c := fun hbc => hdist (Or.inr ⟨rfl, hbc⟩)
        rw [segment_symm] at hz2
        exact ⟨a, Or.inl rfl, Or.inr rfl, star a b c e (hsymm _ _ f) hbc z hz1 hz2⟩
      by_cases hbc : b = c
      · subst hbc
        rw [segment_symm] at hz1
        exact ⟨b, Or.inr rfl, Or.inl rfl, star b a d (hsymm _ _ e) f had z hz1 hz2⟩
      by_cases hbd : b = d
      · subst hbd
        rw [segment_symm] at hz1 hz2
        exact ⟨b, Or.inr rfl, Or.inr rfl,
          star b a c (hsymm _ _ e) (hsymm _ _ f) hac z hz1 hz2⟩
      exact absurd ((segMeetR_toR _ _ _ _).1
        ((segMeetR_iff (hne a b e) (hne c d f)).2 ⟨z, hz1, hz2⟩)) (h5 a b c d e f hac had hbc hbd)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hne : ∀ u v, adj u v → (toR (pos u)).1 ≠ (toR (pos v)).1 := fun u v e =>
      toR_fst_ne (h2 u v (fun huv => hirr v (huv ▸ e)))
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · intro u v t e n1 n2 hon
      rcases h4 u v t e ((onSegR_iff (hne u v e)).1 ((onSegR_toR _ _ _).2 hon)) with h | h
      · exact n1 h
      · exact n2 h
    · intro a b c d e f n1 n2 n3 n4 hm
      obtain ⟨z, hz1, hz2⟩ := (segMeetR_iff (hne a b e) (hne c d f)).1 ((segMeetR_toR _ _ _ _).2 hm)
      obtain ⟨v, hv1, hv2, -⟩ := h5 a b c d e f
        (by rintro (⟨h, -⟩ | ⟨h, -⟩); exact n1 h; exact n2 h) z hz1 hz2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact n1 h
      · exact n2 h
      · exact n3 h
      · exact n4 h
    · intro a b d e f n ho
      obtain ⟨z, hza, hz1, hz2⟩ := (overlapR_iff (hne a b e) (hne a d f)).1 ((overlapR_toR _ _ _).2 ho)
      have hab : a ≠ b := fun h => hirr b (h ▸ e)
      obtain ⟨v, hv1, hv2, hz⟩ := h5 a b a d e f
        (by rintro (⟨-, h⟩ | ⟨h, h'⟩); exact n h; exact hab h'.symm) z hz1 hz2
      rcases hv1 with rfl | rfl
      · exact hza hz
      · rcases hv2 with h | h
        · exact hab h.symm
        · exact n h

lemma adj_irrefl : ∀ v, ¬ adj v v := by decide
lemma adj_symm : ∀ u v, adj u v → adj v u := fun _ _ h => h.symm

/-- **Theorem 1 of the paper, stated with real segments.** -/
theorem main_theorem_geom :
    (¬ ∃ pos : Fin 7 → Pt, IsDrawingGeom adj 7 8 pos) ∧
    (¬ ∃ pos : Fin 7 → Pt, IsDrawingGeom adj 8 7 pos) ∧
    (∃ pos : Fin 7 → Pt, IsDrawingGeom adj 7 9 pos) ∧
    (∀ (w h : ℕ) (pos : Fin 7 → Pt), IsDrawingGeom adj w h pos → 16 ≤ w + h) := by
  obtain ⟨m1, m2, ⟨p, m3⟩, m4⟩ := main_theorem
  refine ⟨?_, ?_, ⟨p, (isDrawing_iff_geom adj_irrefl adj_symm 7 9 p).1 m3⟩, ?_⟩
  · rintro ⟨pos, hD⟩
    exact m1 ⟨pos, (isDrawing_iff_geom adj_irrefl adj_symm 7 8 pos).2 hD⟩
  · rintro ⟨pos, hD⟩
    exact m2 ⟨pos, (isDrawing_iff_geom adj_irrefl adj_symm 8 7 pos).2 hD⟩
  · intro w h pos hD
    exact m4 w h pos ((isDrawing_iff_geom adj_irrefl adj_symm w h pos).2 hD)

end B7

#print axioms B7.fig2_isDrawing
#print axioms B7.no_drawing_7x8
#print axioms B7.no_drawing_8x7
#print axioms B7.main_theorem
#print axioms B7.isDrawing_iff_geom
#print axioms B7.main_theorem_geom
