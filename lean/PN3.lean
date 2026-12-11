import Mathlib.Tactic
import Mathlib.Analysis.Convex.Segment

/-!
# The cube of a path `P_n^3` with outer face `012`

Theorem 2 of the paper for every `n ≥ 3`, Lemma 5 (both directions), and the lower bounds for
`6 ≤ n ≤ 9` (hence the exact number of grid lines for `3 ≤ n ≤ 9`). See README.md in this
folder. Part 1 repeats, unchanged, the definitions and general lemmas of `B7.lean`.
-/

set_option Elab.async false

namespace Grid

/-! ## Part 1. Drawings (as in `B7.lean`) -/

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
    (hD : IsDrawing adj w h pos) : IsDrawing adj w h (fun v => Grid.flipX (w - 1) (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c, orient (Grid.flipX (w - 1) a) (Grid.flipX (w - 1) b) (Grid.flipX (w - 1) c)
      = - orient a b c := by
    intro a b c; simp only [orient, Grid.flipX]; ring
  have hS : ∀ a b p, OnSeg (Grid.flipX (w - 1) a) (Grid.flipX (w - 1) b) (Grid.flipX (w - 1) p)
      ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [Grid.flipX, min_le_iff, le_max_iff, neg_eq_zero]
    omega
  have hV : ∀ a b d, Overlap (Grid.flipX (w - 1) a) (Grid.flipX (w - 1) b) (Grid.flipX (w - 1) d)
      ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO, neg_eq_zero]
    have : (w - 1 - b.1 - (w - 1 - a.1)) * (w - 1 - d.1 - (w - 1 - a.1)) =
        (b.1 - a.1) * (d.1 - a.1) := by ring
    simp only [Grid.flipX, this]
  obtain ⟨g4, g5, g6⟩ := planar_map (Grid.flipX (w - 1)) hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => ?_, fun u v huv => h3 u v huv, g4, g5, g6⟩
  · have := h1 v; simp only [Grid.flipX]; omega
  · have := h2 u v huv; simp only [Grid.flipX]; omega

lemma IsDrawing.flipY {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) : IsDrawing adj w h (fun v => Grid.flipY (h - 1) (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c, orient (Grid.flipY (h - 1) a) (Grid.flipY (h - 1) b) (Grid.flipY (h - 1) c)
      = - orient a b c := by
    intro a b c; simp only [orient, Grid.flipY]; ring
  have hS : ∀ a b p, OnSeg (Grid.flipY (h - 1) a) (Grid.flipY (h - 1) b) (Grid.flipY (h - 1) p)
      ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [Grid.flipY, min_le_iff, le_max_iff, neg_eq_zero]
    omega
  have hV : ∀ a b d, Overlap (Grid.flipY (h - 1) a) (Grid.flipY (h - 1) b) (Grid.flipY (h - 1) d)
      ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO, neg_eq_zero]
    have : (h - 1 - b.2 - (h - 1 - a.2)) * (h - 1 - d.2 - (h - 1 - a.2)) =
        (b.2 - a.2) * (d.2 - a.2) := by ring
    simp only [Grid.flipY, this]
  obtain ⟨g4, g5, g6⟩ := planar_map (Grid.flipY (h - 1)) hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => h2 u v huv, fun u v huv => ?_, g4, g5, g6⟩
  · have := h1 v; simp only [Grid.flipY]; omega
  · have := h3 u v huv; simp only [Grid.flipY]; omega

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

/-- A drawing on a grid is also a drawing on every larger grid. -/
lemma IsDrawing.mono {V : Type} {adj : V → V → Prop} {w h w' h' : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) (hw : w ≤ w') (hh : h ≤ h') : IsDrawing adj w' h' pos := by
  obtain ⟨h1, h2⟩ := hD
  refine ⟨fun v => ?_, h2⟩
  have := h1 v
  omega

/-! ### Equivalence with the definition by real segments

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

/-! ## Part 2. The cube of a path and drawings with outer face `012` -/

/-- Adjacency in `P_n^3` (vertices `0, ..., n-1`): `u` and `v` are adjacent iff
`1 ≤ |u - v| ≤ 3` (Section 5 of the paper). -/
def P3adj (n : ℕ) (u v : Fin n) : Prop :=
  u.val ≠ v.val ∧ u.val ≤ v.val + 3 ∧ v.val ≤ u.val + 3

instance (n : ℕ) : DecidableRel (P3adj n) := fun u v => by unfold P3adj; infer_instance

lemma P3adj_irrefl (n : ℕ) : ∀ v, ¬ P3adj n v v := fun _ h => h.1 rfl
lemma P3adj_symm (n : ℕ) : ∀ u v, P3adj n u v → P3adj n v u :=
  fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩

/-- `q` is strictly inside the triangle `abc`: `or(a,b,q)`, `or(b,c,q)`, `or(c,a,q)` are nonzero
and have the same sign (the criterion of Section 2 of the paper). -/
def StrictIn (a b c q : Pt) : Prop :=
  (0 < orient a b q ∧ 0 < orient b c q ∧ 0 < orient c a q) ∨
  (orient a b q < 0 ∧ orient b c q < 0 ∧ orient c a q < 0)

instance (a b c q : Pt) : Decidable (StrictIn a b c q) := by unfold StrictIn; infer_instance

/-- A drawing of `P_n^3` with outer face `012` on the `w × h` grid: a planar straight-line
non-aligned drawing in which every vertex other than `0, 1, 2` lies strictly inside the
triangle of `0, 1, 2`. -/
def DrawingOuter012 (n w h : ℕ) (pos : Fin n → Pt) : Prop :=
  IsDrawing (P3adj n) w h pos ∧
  ∀ a b c v : Fin n, a.val = 0 → b.val = 1 → c.val = 2 → 3 ≤ v.val →
    StrictIn (pos a) (pos b) (pos c) (pos v)

/-- A nested sequence `p_0, ..., p_{n-1}` (Section 5 of the paper): distinct `x`-coordinates,
distinct `y`-coordinates, `p_0, p_1, p_2` not collinear, and `p_j` strictly inside
`p_{j-3} p_{j-2} p_{j-1}` for `3 ≤ j ≤ n-1`. -/
def Nested (n : ℕ) (p : ℕ → Pt) : Prop :=
  (∀ i j, i < n → j < n → i ≠ j → (p i).1 ≠ (p j).1) ∧
  (∀ i j, i < n → j < n → i ≠ j → (p i).2 ≠ (p j).2) ∧
  orient (p 0) (p 1) (p 2) ≠ 0 ∧
  ∀ j, 3 ≤ j → j < n → StrictIn (p (j - 3)) (p (j - 2)) (p (j - 1)) (p j)

/-! ### Open triangles in the real plane -/

/-- The open triangle `abc` in `ℝ²`: the points `z` with `or(a,b,z)`, `or(b,c,z)`, `or(c,a,z)`
nonzero and of the same sign. -/
def OT (a b c : RPt) : Set RPt :=
  {z | (0 < orientR a b z ∧ 0 < orientR b c z ∧ 0 < orientR c a z) ∨
       (orientR a b z < 0 ∧ orientR b c z < 0 ∧ orientR c a z < 0)}

lemma strictIn_iff (a b c x : Pt) : StrictIn a b c x ↔ toR x ∈ OT (toR a) (toR b) (toR c) := by
  simp only [StrictIn, OT, Set.mem_ofPred_eq, orientR_toR, Int.cast_pos, Int.cast_lt_zero]

lemma orientR_sum (a b c z : RPt) :
    orientR a b z + orientR b c z + orientR c a z = orientR a b c := by
  unfold orientR; ring

lemma orientR_anti (a b z : RPt) : orientR b a z = - orientR a b z := by unfold orientR; ring

lemma orientR_cyc (a b c : RPt) : orientR b c a = orientR a b c := by unfold orientR; ring

lemma OT_rot (a b c : RPt) : OT b c a = OT a b c := by
  ext z; simp only [OT, Set.mem_ofPred_eq]; tauto

lemma orientR_seg {x y a b z : RPt} {t : ℝ} (e1 : z.1 = a.1 + t * (b.1 - a.1))
    (e2 : z.2 = a.2 + t * (b.2 - a.2)) :
    orientR x y z = (1 - t) * orientR x y a + t * orientR x y b := by
  unfold orientR; rw [e1, e2]; ring

/-- A point of the closed side `ab` is not in the open triangle `abc`. -/
lemma side_not_OT {a b c z : RPt} (hz : z ∈ segment ℝ a b) : z ∉ OT a b c := by
  obtain ⟨t, -, -, e1, e2⟩ := mem_seg.1 hz
  have h : orientR a b z = 0 := by rw [orientR_seg e1 e2]; unfold orientR; ring
  simp only [OT, Set.mem_ofPred_eq, h, lt_irrefl, false_and, or_self, not_false_eq_true]

/-- Every closed side of a triangle is disjoint from the open triangle. -/
lemma OT_side {x y w u v : RPt} (hu : u = x ∨ u = y ∨ u = w) (hv : v = x ∨ v = y ∨ v = w)
    (huv : u ≠ v) : Disjoint (OT x y w) (segment ℝ u v) := by
  rw [Set.disjoint_left]
  intro z hz hs
  have h2 : z ∈ OT y w x := by rw [OT_rot]; exact hz
  have h3 : z ∈ OT w x y := by rw [OT_rot, OT_rot]; exact hz
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact huv rfl
  · exact side_not_OT hs hz
  · rw [segment_symm] at hs; exact side_not_OT hs h3
  · rw [segment_symm] at hs; exact side_not_OT hs hz
  · exact huv rfl
  · exact side_not_OT hs h2
  · exact side_not_OT hs h3
  · rw [segment_symm] at hs; exact side_not_OT hs h2
  · exact huv rfl

lemma corner_not_OT {x y w u : RPt} (hu : u = x ∨ u = y ∨ u = w) : u ∉ OT x y w := by
  intro h
  rcases hu with rfl | rfl | rfl
  · exact side_not_OT (left_mem_segment ℝ u y) h
  · exact side_not_OT (right_mem_segment ℝ x u) h
  · have h2 : u ∈ OT y u x := by rw [OT_rot]; exact h
    exact side_not_OT (right_mem_segment ℝ y u) h2

/-- If `p` is in the open triangle `abc`, the segment from `p` to the corner `a`, without `a`,
lies in the open triangle. -/
lemma seg_OT {a b c p z : RPt} (hp : p ∈ OT a b c) (hz : z ∈ segment ℝ p a) (hza : z ≠ a) :
    z ∈ OT a b c := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg.1 hz
  have ht : t < 1 := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hza; subst h
      exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)
  have s := orientR_sum a b c p
  have k1 : orientR a b z = (1 - t) * orientR a b p := by
    rw [orientR_seg e1 e2]; unfold orientR; ring
  have k2 : orientR b c z = (1 - t) * orientR b c p + t * orientR a b c := by
    rw [orientR_seg e1 e2]; unfold orientR; ring
  have k3 : orientR c a z = (1 - t) * orientR c a p := by
    rw [orientR_seg e1 e2]; unfold orientR; ring
  have hpos : 0 < 1 - t := by linarith
  simp only [OT, Set.mem_ofPred_eq] at hp ⊢
  rw [k1, k2, k3]
  rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
  · left
    have hD : 0 < orientR a b c := by linarith
    exact ⟨mul_pos hpos q1, by nlinarith [mul_pos hpos q2, mul_nonneg h0 hD.le],
      mul_pos hpos q3⟩
  · right
    have hD : orientR a b c < 0 := by linarith
    exact ⟨mul_neg_of_pos_of_neg hpos q1,
      by nlinarith [mul_neg_of_pos_of_neg hpos q2, mul_nonpos_of_nonneg_of_nonpos h0 hD.le],
      mul_neg_of_pos_of_neg hpos q3⟩

/-- The same for the three corners. -/
lemma seg_OT' {a b c p z u : RPt} (hp : p ∈ OT a b c) (hu : u = a ∨ u = b ∨ u = c)
    (hz : z ∈ segment ℝ p u) : z = u ∨ z ∈ OT a b c := by
  by_cases hzu : z = u
  · exact Or.inl hzu
  right
  rcases hu with rfl | rfl | rfl
  · exact seg_OT hp hz hzu
  · have hp' : p ∈ OT u c a := by rw [OT_rot]; exact hp
    have := seg_OT hp' hz hzu
    rw [OT_rot] at this; exact this
  · have hp' : p ∈ OT u a b := by rw [OT_rot, OT_rot]; exact hp
    have := seg_OT hp' hz hzu
    rw [OT_rot, OT_rot] at this; exact this

/-- If `p` is in the open triangle `abc`, then the open triangle `pbc` is contained in it. -/
lemma OT_sub {a b c p : RPt} (hp : p ∈ OT a b c) : OT p b c ⊆ OT a b c := by
  intro z hz
  have i1 : orientR b c p * orientR a b z =
      orientR a b c * orientR p b z + orientR a b p * orientR b c z := by unfold orientR; ring
  have i2 : orientR b c p * orientR c a z =
      orientR a b c * orientR c p z + orientR c a p * orientR b c z := by unfold orientR; ring
  have s := orientR_sum a b c p
  have s' := orientR_sum p b c z
  have e : orientR p b c = orientR b c p := by unfold orientR; ring
  simp only [OT, Set.mem_ofPred_eq] at hp hz ⊢
  rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases hz with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
  · left
    have hD : 0 < orientR a b c := by linarith
    refine ⟨?_, z2, ?_⟩
    · nlinarith [mul_pos hD z1, mul_pos q1 z2]
    · nlinarith [mul_pos hD z3, mul_pos q3 z2]
  · exfalso; linarith
  · exfalso; linarith
  · right
    have hD : orientR a b c < 0 := by linarith
    refine ⟨?_, z2, ?_⟩
    · nlinarith [mul_pos_of_neg_of_neg hD z1, mul_pos_of_neg_of_neg q1 z2]
    · nlinarith [mul_pos_of_neg_of_neg hD z3, mul_pos_of_neg_of_neg q3 z2]

/-- The three triangles into which an inner point `p` divides `abc` are contained in it. -/
lemma OT_sub3 {a b c p : RPt} (hp : p ∈ OT a b c) :
    OT p b c ⊆ OT a b c ∧ OT a p c ⊆ OT a b c ∧ OT a b p ⊆ OT a b c := by
  refine ⟨OT_sub hp, ?_, ?_⟩
  · have hp' : p ∈ OT b c a := by rw [OT_rot]; exact hp
    have := OT_sub hp'
    rw [OT_rot a p c, OT_rot a b c] at this
    exact this
  · have hp' : p ∈ OT c a b := by rw [OT_rot, OT_rot]; exact hp
    have := OT_sub hp'
    rw [← OT_rot p a b, OT_rot b c a, OT_rot a b c] at this
    exact this

/-- The three triangles into which an inner point divides `abc` are pairwise disjoint. -/
lemma OT_disj {a b c p : RPt} (hp : p ∈ OT a b c) :
    Disjoint (OT p b c) (OT a p c) ∧ Disjoint (OT p b c) (OT a b p) ∧
    Disjoint (OT a p c) (OT a b p) := by
  have s := orientR_sum a b c p
  have e1 : orientR p b c = orientR b c p := by unfold orientR; ring
  have e2 : orientR a p c = orientR c a p := by unfold orientR; ring
  simp only [OT, Set.mem_ofPred_eq] at hp
  refine ⟨Set.disjoint_left.2 fun z h1 h2 => ?_, Set.disjoint_left.2 fun z h1 h2 => ?_,
    Set.disjoint_left.2 fun z h1 h2 => ?_⟩
  · have t1 := orientR_sum p b c z
    have t2 := orientR_sum a p c z
    have a1 : orientR c p z = - orientR p c z := by unfold orientR; ring
    simp only [OT, Set.mem_ofPred_eq] at h1 h2
    rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases h1 with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ <;>
      rcases h2 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ <;> linarith
  · have t1 := orientR_sum p b c z
    have t2 := orientR_sum a b p z
    have a1 : orientR p b z = - orientR b p z := by unfold orientR; ring
    simp only [OT, Set.mem_ofPred_eq] at h1 h2
    rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases h1 with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ <;>
      rcases h2 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ <;> linarith
  · have t1 := orientR_sum a p c z
    have t2 := orientR_sum a b p z
    have a1 : orientR a p z = - orientR p a z := by unfold orientR; ring
    simp only [OT, Set.mem_ofPred_eq] at h1 h2
    rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases h1 with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ <;>
      rcases h2 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ <;> linarith

/-- If `p` is in the open triangle `abc`, the segment `pa` misses the open triangle `pbc`. -/
lemma seg_not_OT {a b c p z : RPt} (hp : p ∈ OT a b c) (hz : z ∈ segment ℝ p a) :
    z ∉ OT p b c := by
  obtain ⟨t, h0, -, e1, e2⟩ := mem_seg.1 hz
  have k : orientR p b z = - t * orientR a b p := by
    rw [orientR_seg e1 e2]; unfold orientR; ring
  have s := orientR_sum a b c p
  have s' := orientR_sum p b c z
  have e : orientR p b c = orientR b c p := by unfold orientR; ring
  intro hz'
  simp only [OT, Set.mem_ofPred_eq] at hp hz'
  rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases hz' with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
  · nlinarith [mul_nonneg h0 q1.le]
  · linarith
  · linarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 q1.le]

/-- Segments from an inner point to two different corners meet only at the inner point. -/
lemma seg_seg {a b p z : RPt} (hne : orientR a b p ≠ 0) (h1 : z ∈ segment ℝ p a)
    (h2 : z ∈ segment ℝ p b) : z = p := by
  obtain ⟨t, -, -, e1, e2⟩ := mem_seg.1 h1
  obtain ⟨s, -, -, f1, f2⟩ := mem_seg.1 h2
  have k1 : orientR p a z = 0 := by rw [orientR_seg e1 e2]; unfold orientR; ring
  have k2 : orientR p a z = s * orientR a b p := by rw [orientR_seg f1 f2]; unfold orientR; ring
  have hs : s = 0 := by
    rw [k2] at k1
    rcases mul_eq_zero.1 k1 with h | h
    · exact h
    · exact absurd h hne
  subst hs
  exact Prod.ext (by rw [f1]; ring) (by rw [f2]; ring)

lemma OT_orient_ne {a b c p : RPt} (hp : p ∈ OT a b c) :
    orientR a b p ≠ 0 ∧ orientR b c p ≠ 0 ∧ orientR c a p ≠ 0 := by
  simp only [OT, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
  · exact ⟨q1.ne', q2.ne', q3.ne'⟩
  · exact ⟨q1.ne, q2.ne, q3.ne⟩

/-! ### Lemma 5, "if" direction: a nested sequence is a drawing with outer face `012` -/

/-- Adjacency of `P_n^3` on natural numbers. -/
def A3 (u v : ℕ) : Prop := u ≠ v ∧ u ≤ v + 3 ∧ v ≤ u + 3

/-- The placement of the vertices `0, ..., j-1` is planar. -/
def Plan (q : ℕ → RPt) (j : ℕ) : Prop :=
  (∀ u v t, u < j → v < j → t < j → A3 u v → q t ∈ segment ℝ (q u) (q v) → t = u ∨ t = v) ∧
  (∀ a b c d, a < j → b < j → c < j → d < j → A3 a b → A3 c d →
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → ∀ z, z ∈ segment ℝ (q a) (q b) →
    z ∈ segment ℝ (q c) (q d) → ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = q v)

/-- An open set that is a face of the placement of `0, ..., j-1`: inside the outer triangle,
and free of vertices and edges. -/
def Good (q : ℕ → RPt) (j : ℕ) (S : Set RPt) : Prop :=
  S ⊆ OT (q 0) (q 1) (q 2) ∧ (∀ v, v < j → q v ∉ S) ∧
  (∀ a b, a < j → b < j → A3 a b → Disjoint S (segment ℝ (q a) (q b)))

/-- The invariant after placing `0, ..., m+2`. -/
def Inv (q : ℕ → RPt) (m : ℕ) : Prop :=
  Plan q (m + 3) ∧ ∃ rest : List (Set RPt),
    (OT (q m) (q (m + 1)) (q (m + 2)) :: rest).Pairwise Disjoint ∧
    ∀ S ∈ OT (q m) (q (m + 1)) (q (m + 2)) :: rest, Good q (m + 3) S

lemma inv_base {q : ℕ → RPt} (hD : orientR (q 0) (q 1) (q 2) ≠ 0) : Inv q 0 := by
  have key : ∀ u v t, u < 3 → v < 3 → t < 3 → u ≠ v → t ≠ u → t ≠ v →
      orientR (q u) (q v) (q t) ≠ 0 := by
    have o1 : orientR (q 1) (q 2) (q 0) ≠ 0 := by rw [orientR_cyc]; exact hD
    have o2 : orientR (q 2) (q 0) (q 1) ≠ 0 := by rw [orientR_cyc, orientR_cyc]; exact hD
    have o3 : orientR (q 1) (q 0) (q 2) ≠ 0 := by rw [orientR_anti]; exact neg_ne_zero.2 hD
    have o4 : orientR (q 2) (q 1) (q 0) ≠ 0 := by rw [orientR_anti]; exact neg_ne_zero.2 o1
    have o5 : orientR (q 0) (q 2) (q 1) ≠ 0 := by rw [orientR_anti]; exact neg_ne_zero.2 o2
    intro u v t hu hv ht huv htu htv
    interval_cases u <;> interval_cases v <;> interval_cases t <;>
      first | assumption | (exfalso; omega)
  have nseg : ∀ u v t, u < 3 → v < 3 → t < 3 → u ≠ v → t ≠ u → t ≠ v →
      q t ∉ segment ℝ (q u) (q v) := by
    intro u v t hu hv ht huv htu htv hs
    obtain ⟨s, -, -, e1, e2⟩ := mem_seg.1 hs
    apply key u v t hu hv ht huv htu htv
    rw [orientR_seg e1 e2]; unfold orientR; ring
  -- two sides at a common corner meet only in the corner
  have meet : ∀ x y y', x < 3 → y < 3 → y' < 3 → x ≠ y → x ≠ y' → y ≠ y' → ∀ z,
      z ∈ segment ℝ (q x) (q y) → z ∈ segment ℝ (q x) (q y') → z = q x := by
    intro x y y' hx hy hy' n1 n2 n3 z h1 h2
    apply seg_seg _ h1 h2
    exact key y y' x hy hy' hx n3 n1 n2
  refine ⟨⟨?_, ?_⟩, [], List.pairwise_singleton _ _, ?_⟩
  · intro u v t hu hv ht huv hs
    by_contra hc
    push Not at hc
    exact nseg u v t hu hv ht huv.1 hc.1 hc.2 hs
  · intro a b c d ha hb hc hd hab hcd hdist z h1 h2
    have hab' := hab.1
    have hcd' := hcd.1
    have cases : (a = c ∧ b ≠ d) ∨ (a = d ∧ b ≠ c) ∨ (b = c ∧ a ≠ d) ∨ (b = d ∧ a ≠ c) := by
      omega
    rcases cases with ⟨rfl, n⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩
    · exact ⟨a, Or.inl rfl, Or.inl rfl, meet a b d ha hb hd hab' hcd' n z h1 h2⟩
    · rw [segment_symm] at h2
      exact ⟨a, Or.inl rfl, Or.inr rfl, meet a b c ha hb hc hab' (Ne.symm hcd') n z h1 h2⟩
    · rw [segment_symm] at h1
      exact ⟨b, Or.inr rfl, Or.inl rfl,
        meet b a d hb ha hd (Ne.symm hab') hcd' n z h1 h2⟩
    · rw [segment_symm] at h1 h2
      exact ⟨b, Or.inr rfl, Or.inr rfl,
        meet b a c hb ha hc (Ne.symm hab') (Ne.symm hcd') n z h1 h2⟩
  · intro S hS
    simp only [List.mem_singleton] at hS
    subst hS
    refine ⟨fun z hz => hz, ?_, ?_⟩
    · intro v hv
      apply corner_not_OT
      interval_cases v <;> simp
    · intro a b ha hb hab
      apply OT_side
      · interval_cases a <;> simp
      · interval_cases b <;> simp
      · intro e
        have hab1 := hab.1
        apply key a b (3 - a - b) ha hb (by omega) hab.1 (by omega) (by omega)
        rw [e]; unfold orientR; ring

lemma inv_step {q : ℕ → RPt} {m : ℕ}
    (hinj : ∀ u v, u < m + 4 → v < m + 4 → q u = q v → u = v)
    (hI : Inv q m) (hp : q (m + 3) ∈ OT (q m) (q (m + 1)) (q (m + 2))) : Inv q (m + 1) := by
  obtain ⟨⟨P4, P5⟩, rest, hpw, hgood⟩ := hI
  set a := q m with ha
  set b := q (m + 1) with hb
  set c := q (m + 2) with hc
  set p := q (m + 3) with hpdef
  set Δ := OT a b c with hΔ
  have gΔ := hgood Δ (by simp)
  obtain ⟨gΔ1, gΔ2, gΔ3⟩ := gΔ
  have hrest : ∀ S ∈ rest, Disjoint Δ S := (List.pairwise_cons.1 hpw).1
  have hpwr : rest.Pairwise Disjoint := (List.pairwise_cons.1 hpw).2
  have gr : ∀ S ∈ rest, Good q (m + 3) S := fun S hS => hgood S (List.mem_cons_of_mem _ hS)
  obtain ⟨s1, s2, s3⟩ := OT_sub3 hp
  obtain ⟨d1, d2, d3⟩ := OT_disj hp
  have hpo := OT_orient_ne hp
  -- the new edges join `m+3` to `m, m+1, m+2`
  have newadj : ∀ d, d < m + 4 → A3 (m + 3) d → m ≤ d ∧ d ≤ m + 2 := by
    intro d hd h; unfold A3 at h; omega
  have corner : ∀ d, m ≤ d → d ≤ m + 2 → q d = a ∨ q d = b ∨ q d = c := by
    intro d h1 h2
    have : m = d ∨ m + 1 = d ∨ m + 2 = d := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- a new segment lies in `Δ`, except for its old end point
  have hseg : ∀ d, m ≤ d → d ≤ m + 2 → ∀ z ∈ segment ℝ p (q d), z = q d ∨ z ∈ Δ :=
    fun d h1 h2 z hz => seg_OT' hp (corner d h1 h2) hz
  have pnot : ∀ v, v < m + 3 → q v ≠ p := by
    intro v hv e; have := hinj v (m + 3) (by omega) (by omega) e; omega
  -- the old edges miss `Δ`; `p` is in `Δ`
  have p_not_old : ∀ u v, u < m + 3 → v < m + 3 → A3 u v → p ∉ segment ℝ (q u) (q v) :=
    fun u v hu hv h hs => Set.disjoint_left.1 (gΔ3 u v hu hv h) hp hs
  -- segments from `p` to two different corners meet only at `p`
  have pp : ∀ d d', m ≤ d → d ≤ m + 2 → m ≤ d' → d' ≤ m + 2 → d ≠ d' → ∀ z,
      z ∈ segment ℝ p (q d) → z ∈ segment ℝ p (q d') → z = p := by
    intro d d' h1 h2 h3 h4 hdd z z1 z2
    apply seg_seg _ z1 z2
    have e : ∀ x y, orientR (q x) (q y) p = - orientR (q y) (q x) p := fun x y => by
      rw [orientR_anti]
    have : (m = d ∧ m + 1 = d') ∨ (m + 1 = d ∧ m + 2 = d') ∨ (m + 2 = d ∧ m = d') ∨
        (m + 1 = d ∧ m = d') ∨ (m + 2 = d ∧ m + 1 = d') ∨ (m = d ∧ m + 2 = d') := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpo.1
    · exact hpo.2.1
    · exact hpo.2.2
    · rw [e]; exact neg_ne_zero.2 hpo.1
    · rw [e]; exact neg_ne_zero.2 hpo.2.1
    · rw [e]; exact neg_ne_zero.2 hpo.2.2
  -- an edge at `m+3` written as a segment from `p`
  have norm : ∀ x y, x < m + 4 → y < m + 4 → A3 x y → (x = m + 3 ∨ y = m + 3) →
      ∃ d, m ≤ d ∧ d ≤ m + 2 ∧ (x = d ∨ y = d) ∧ (x = m + 3 ∨ y = m + 3) ∧
        segment ℝ (q x) (q y) = segment ℝ p (q d) := by
    intro x y hx hy h hxy
    rcases hxy with rfl | rfl
    · obtain ⟨h1, h2⟩ := newadj y hy h
      exact ⟨y, h1, h2, Or.inr rfl, Or.inl rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := newadj x hx ⟨Ne.symm h.1, h.2.2, h.2.1⟩
      exact ⟨x, h1, h2, Or.inl rfl, Or.inr rfl, segment_symm ℝ _ _⟩
  refine ⟨⟨?_, ?_⟩, OT a p c :: OT a b p :: rest, ?_, ?_⟩
  · -- vertices on edges
    intro u v t hu hv ht huv hs
    by_cases hnew : u = m + 3 ∨ v = m + 3
    · obtain ⟨d, h1, h2, hd, hn, e⟩ := norm u v hu hv huv hnew
      rw [e] at hs
      by_cases htn : t = m + 3
      · rcases hn with h | h <;> [exact Or.inl (htn.trans h.symm); exact Or.inr (htn.trans h.symm)]
      · rcases hseg d h1 h2 _ hs with h | h
        · have := hinj t d ht (by omega) h
          rcases hd with h' | h' <;> [exact Or.inl (this.trans h'.symm);
            exact Or.inr (this.trans h'.symm)]
        · exact absurd h (gΔ2 t (by omega))
    · push Not at hnew
      by_cases htn : t = m + 3
      · subst htn; exact absurd hs (p_not_old u v (by omega) (by omega) huv)
      · exact P4 u v t (by omega) (by omega) (by omega) huv hs
  · -- edges meet only at common end vertices
    intro x y x' y' hx hy hx' hy' hxy hxy' hdist z h1 h2
    by_cases n1 : x = m + 3 ∨ y = m + 3
    · obtain ⟨d, k1, k2, hd, hn, e⟩ := norm x y hx hy hxy n1
      rw [e] at h1
      by_cases n2 : x' = m + 3 ∨ y' = m + 3
      · obtain ⟨d', k1', k2', hd', hn', e'⟩ := norm x' y' hx' hy' hxy' n2
        rw [e'] at h2
        have hdd : d ≠ d' := by
          intro hdd; subst hdd; apply hdist; unfold A3 at hxy hxy'; omega
        refine ⟨m + 3, ?_, ?_, pp d d' k1 k2 k1' k2' hdd z h1 h2⟩
        · rcases hn with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rcases hn' with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
      · push Not at n2
        rcases hseg d k1 k2 z h1 with h | h
        · subst h
          have := P4 x' y' d (by omega) (by omega) (by omega) hxy' h2
          refine ⟨d, ?_, this, rfl⟩
          rcases hd with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · exact absurd h2 (Set.disjoint_left.1 (gΔ3 x' y' (by omega) (by omega) hxy') h)
    · push Not at n1
      by_cases n2 : x' = m + 3 ∨ y' = m + 3
      · obtain ⟨d', k1', k2', hd', -, e'⟩ := norm x' y' hx' hy' hxy' n2
        rw [e'] at h2
        rcases hseg d' k1' k2' z h2 with h | h
        · subst h
          have := P4 x y d' (by omega) (by omega) (by omega) hxy h1
          refine ⟨d', this, ?_, rfl⟩
          rcases hd' with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · exact absurd h1 (Set.disjoint_left.1 (gΔ3 x y (by omega) (by omega) hxy) h)
      · push Not at n2
        exact P5 x y x' y' (by omega) (by omega) (by omega) (by omega) hxy hxy' hdist z h1 h2
  · -- the new faces are pairwise disjoint
    show (OT b c p :: OT a p c :: OT a b p :: rest).Pairwise Disjoint
    rw [OT_rot p b c]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hpwr))
    · intro S hS
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | hS
      · exact d1
      · exact d2
      · exact (hrest S hS).mono_left s1
    · intro S hS
      simp only [List.mem_cons] at hS
      rcases hS with rfl | hS
      · exact d3
      · exact (hrest S hS).mono_left s2
    · intro S hS
      exact (hrest S hS).mono_left s3
  · -- every face is good
    show ∀ S ∈ OT b c p :: OT a p c :: OT a b p :: rest, Good q (m + 1 + 3) S
    rw [OT_rot p b c]
    -- the three new faces
    have newgood : ∀ S, S ⊆ Δ → p ∉ S →
        (∀ d, m ≤ d → d ≤ m + 2 → Disjoint S (segment ℝ p (q d))) →
        Good q (m + 1 + 3) S := by
      intro S hsub hpS hnewe
      refine ⟨hsub.trans gΔ1, ?_, ?_⟩
      · intro v hv
        by_cases hvn : v = m + 3
        · subst hvn; exact hpS
        · exact fun h => gΔ2 v (by omega) (hsub h)
      · intro x y hx hy hxy
        by_cases n1 : x = m + 3 ∨ y = m + 3
        · obtain ⟨d, k1, k2, -, -, e⟩ := norm x y (by omega) (by omega) hxy n1
          rw [e]; exact hnewe d k1 k2
        · push Not at n1
          exact (gΔ3 x y (by omega) (by omega) hxy).mono_left hsub
    intro S hS
    simp only [List.mem_cons] at hS
    rcases hS with rfl | rfl | rfl | hS
    · -- the face `p b c`
      refine newgood _ s1 (corner_not_OT (Or.inl rfl)) ?_
      intro d k1 k2
      have : m = d ∨ m + 1 = d ∨ m + 2 = d := by omega
      rcases this with rfl | rfl | rfl
      · exact Set.disjoint_left.2 fun z hz hs => seg_not_OT hp hs hz
      · exact OT_side (Or.inl rfl) (Or.inr (Or.inl rfl)) (pnot (m + 1) (by omega)).symm
      · exact OT_side (Or.inl rfl) (Or.inr (Or.inr rfl)) (pnot (m + 2) (by omega)).symm
    · -- the face `a p c`
      refine newgood _ s2 (corner_not_OT (Or.inr (Or.inl rfl))) ?_
      intro d k1 k2
      have : m = d ∨ m + 1 = d ∨ m + 2 = d := by omega
      rcases this with rfl | rfl | rfl
      · exact OT_side (Or.inr (Or.inl rfl)) (Or.inl rfl) (pnot m (by omega)).symm
      · have hp' : p ∈ OT b c a := by rw [OT_rot]; exact hp
        exact Set.disjoint_left.2 fun z hz hs =>
          seg_not_OT hp' hs (by rw [OT_rot a p c]; exact hz)
      · exact OT_side (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (pnot (m + 2) (by omega)).symm
    · -- the face `a b p`
      refine newgood _ s3 (corner_not_OT (Or.inr (Or.inr rfl))) ?_
      intro d k1 k2
      have : m = d ∨ m + 1 = d ∨ m + 2 = d := by omega
      rcases this with rfl | rfl | rfl
      · exact OT_side (Or.inr (Or.inr rfl)) (Or.inl rfl) (pnot m (by omega)).symm
      · exact OT_side (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (pnot (m + 1) (by omega)).symm
      · have hp' : p ∈ OT c a b := by rw [OT_rot b c a, OT_rot a b c]; exact hp
        exact Set.disjoint_left.2 fun z hz hs =>
          seg_not_OT hp' hs (by rw [← OT_rot p a b]; exact hz)
    · -- an old face
      obtain ⟨g1, g2, g3⟩ := gr S hS
      have hdis := hrest S hS
      refine ⟨g1, ?_, ?_⟩
      · intro v hv
        by_cases hvn : v = m + 3
        · subst hvn; exact Set.disjoint_left.1 hdis hp
        · exact g2 v (by omega)
      · intro x y hx hy hxy
        by_cases n1 : x = m + 3 ∨ y = m + 3
        · obtain ⟨d, k1, k2, -, -, e⟩ := norm x y (by omega) (by omega) hxy n1
          rw [e]
          refine Set.disjoint_left.2 fun z hz hs => ?_
          rcases hseg d k1 k2 z hs with h | h
          · subst h; exact g2 d (by omega) hz
          · exact Set.disjoint_left.1 hdis h hz
        · push Not at n1
          exact g3 x y (by omega) (by omega) hxy

/-- **Lemma 5 of the paper, "if" direction.** If `p_0, ..., p_{n-1}` is a nested sequence of
points of the `w × h` grid, then `j ↦ p_j` is a drawing of `P_n^3` with outer face `012`. -/
theorem lemma5_nested_drawing {n w h : ℕ} (hn : 3 ≤ n) {p : ℕ → Pt} (hN : Nested n p)
    (hg : ∀ j, j < n → 0 ≤ (p j).1 ∧ (p j).1 < w ∧ 0 ≤ (p j).2 ∧ (p j).2 < h) :
    DrawingOuter012 n w h (fun v => p v.val) := by
  obtain ⟨hx, hy, hD, hst⟩ := hN
  let q : ℕ → RPt := fun j => toR (p j)
  have hinj : ∀ u v, u < n → v < n → q u = q v → u = v := by
    intro u v hu hv e
    by_contra hne
    apply hx u v hu hv hne
    have := congrArg Prod.fst e
    simp only [q, toR] at this
    exact_mod_cast this
  have hD' : orientR (q 0) (q 1) (q 2) ≠ 0 := by
    simp only [q, orientR_toR]; exact_mod_cast hD
  have hin : ∀ m, m + 3 < n → q (m + 3) ∈ OT (q m) (q (m + 1)) (q (m + 2)) := by
    intro m hm
    have := hst (m + 3) (by omega) hm
    simp only [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 1 = m + 2 by omega] at this
    exact (strictIn_iff _ _ _ _).1 this
  have hinv : ∀ m, m + 3 ≤ n → Inv q m := by
    intro m
    induction m with
    | zero => intro _; exact inv_base hD'
    | succ m ih =>
      intro hm
      exact inv_step (fun u v hu hv => hinj u v (by omega) (by omega)) (ih (by omega))
        (hin m (by omega))
  have hP : Plan q n := by
    have := (hinv (n - 3) (by omega)).1
    rwa [show n - 3 + 3 = n by omega] at this
  have hout : ∀ v, 3 ≤ v → v < n → q v ∈ OT (q 0) (q 1) (q 2) := by
    intro v h3 hv
    obtain ⟨-, rest, -, hgood⟩ := hinv (v - 3) (by omega)
    obtain ⟨g1, -, -⟩ := hgood _ (List.mem_cons.2 (Or.inl rfl))
    apply g1
    have := hin (v - 3) (by omega)
    rwa [show v - 3 + 3 = v by omega] at this
  have hG : IsDrawingGeom (P3adj n) w h (fun v => p v.val) := by
    refine ⟨fun v => hg v.val v.isLt, fun u v huv => hx u v u.isLt v.isLt (Fin.val_ne_of_ne huv),
      fun u v huv => hy u v u.isLt v.isLt (Fin.val_ne_of_ne huv), ?_, ?_⟩
    · intro u v t e hs
      rcases hP.1 u v t u.isLt v.isLt t.isLt e hs with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · intro a b c d e f hdist z h1 h2
      have hdist' : ¬ ((a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val)) := by
        rintro (⟨k1, k2⟩ | ⟨k1, k2⟩)
        · exact hdist (Or.inl ⟨Fin.ext k1, Fin.ext k2⟩)
        · exact hdist (Or.inr ⟨Fin.ext k1, Fin.ext k2⟩)
      obtain ⟨v, hv1, hv2, hz⟩ :=
        hP.2 a b c d a.isLt b.isLt c.isLt d.isLt e f hdist' z h1 h2
      have hvn : v < n := by rcases hv1 with rfl | rfl <;> exact Fin.isLt _
      refine ⟨⟨v, hvn⟩, ?_, ?_, hz⟩
      · rcases hv1 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · rcases hv2 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
  refine ⟨(isDrawing_iff_geom (P3adj_irrefl n) (P3adj_symm n) w h _).2 hG, ?_⟩
  intro a b c v ha hb hc hv
  rw [strictIn_iff]
  simp only [ha, hb, hc]
  exact hout v.val hv v.isLt

/-! ## Part 3. Theorem 2: the coordinates of the proof -/

/-- `u_i = (i, i)` -/
def uP (i : ℤ) : Pt := (i, i)
/-- `v_i = (C - i, A + i)` with `C = n - 1 = 3k + r - 1`, `A = k + r` -/
def vP (k r i : ℤ) : Pt := (3 * k + r - 1 - i, k + r + i)
/-- `w_i = (A + i, M - 2i)` with `A = k + r`, `M = 4k + r - 2` -/
def wP (k r i : ℤ) : Pt := (k + r + i, 4 * k + r - 2 - 2 * i)

/-- The sequence `u_0, v_0, w_0, ..., u_{k-1}, v_{k-1}, w_{k-1}, u_k, ..., u_{k+r-1}` of the
proof of Theorem 2, for `n = 3k + r`: entry `j`. -/
def seqP (k r j : ℕ) : Pt :=
  if j < 3 * k then
    (if j % 3 = 0 then uP (j / 3 : ℕ) else if j % 3 = 1 then vP k r (j / 3 : ℕ)
      else wP k r (j / 3 : ℕ))
  else uP ((j : ℤ) - 2 * k)

/-- The placement of the proof of Theorem 2 for `P_n^3`: vertex `j` at `p_j`, with
`k = ⌊n/3⌋`, `r = n mod 3`. -/
def cpt (n j : ℕ) : Pt := seqP (n / 3) (n % 3) j

lemma seq_u {k r i : ℕ} (h : i < k) : seqP k r (3 * i) = uP i := by
  have h1 : 3 * i < 3 * k := by omega
  have h2 : 3 * i % 3 = 0 := by omega
  have h3 : 3 * i / 3 = i := by omega
  simp only [seqP, h1, h2, h3, ↓reduceIte]

lemma seq_v {k r i : ℕ} (h : i < k) : seqP k r (3 * i + 1) = vP k r i := by
  have h1 : 3 * i + 1 < 3 * k := by omega
  have h2 : (3 * i + 1) % 3 = 1 := by omega
  have h3 : (3 * i + 1) / 3 = i := by omega
  simp only [seqP, h1, h2, h3, ↓reduceIte, one_ne_zero]

lemma seq_w {k r i : ℕ} (h : i < k) : seqP k r (3 * i + 2) = wP k r i := by
  have h1 : 3 * i + 2 < 3 * k := by omega
  have h2 : (3 * i + 2) % 3 = 2 := by omega
  have h3 : (3 * i + 2) / 3 = i := by omega
  simp only [seqP, h1, h2, h3, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

lemma seq_t {k r j : ℕ} (h : 3 * k ≤ j) : seqP k r j = uP ((j : ℤ) - 2 * k) := by
  have h1 : ¬ j < 3 * k := by omega
  simp only [seqP, h1, ↓reduceIte]

/-- The grid: columns `0..n-1`, rows `0..n+k-2`. -/
lemma seq_grid (k r j : ℕ) (hk : 1 ≤ k) (hj : j < 3 * k + r) :
    0 ≤ (seqP k r j).1 ∧ (seqP k r j).1 < 3 * k + r ∧
    0 ≤ (seqP k r j).2 ∧ (seqP k r j).2 < 4 * k + r - 1 := by
  unfold seqP
  split_ifs <;> simp only [uP, vP, wP] <;> omega

theorem seq_nested (k r : ℕ) (hk : 1 ≤ k) (hr : r < 3) : Nested (3 * k + r) (seqP k r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    unfold seqP
    split_ifs <;> simp only [uP, vP, wP] <;> omega
  · intro i j hi hj hij
    unfold seqP
    split_ifs <;> simp only [uP, vP, wP] <;> omega
  · have e0 : seqP k r 0 = uP 0 := by simpa using seq_u (k := k) (r := r) (i := 0) (by omega)
    have e1 : seqP k r 1 = vP k r 0 := by simpa using seq_v (k := k) (r := r) (i := 0) (by omega)
    have e2 : seqP k r 2 = wP k r 0 := by simpa using seq_w (k := k) (r := r) (i := 0) (by omega)
    rw [e0, e1, e2]
    simp only [orient, uP, vP, wP]
    have hK : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hR : (0 : ℤ) ≤ r := by positivity
    nlinarith [mul_nonneg hR (by linarith : (0 : ℤ) ≤ 5 * k - 3)]
  · intro j h3 hj
    have hK : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hR0 : (0 : ℤ) ≤ r := by positivity
    have hR2 : (r : ℤ) ≤ 2 := by omega
    obtain ⟨i, t, ht, rfl⟩ : ∃ i t, t < 3 ∧ j = 3 * i + 3 + t :=
      ⟨j / 3 - 1, j % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hI0 : (0 : ℤ) ≤ i := by positivity
    interval_cases t
    · -- (b): `u_{i+1}` strictly inside `u_i v_i w_i`
      have hik : i < k := by omega
      have hIK : (i : ℤ) + 1 ≤ k := by exact_mod_cast hik
      rw [show 3 * i + 3 + 0 - 3 = 3 * i by omega, show 3 * i + 3 + 0 - 2 = 3 * i + 1 by omega,
        show 3 * i + 3 + 0 - 1 = 3 * i + 2 by omega, seq_u hik, seq_v hik, seq_w hik]
      have hn : seqP k r (3 * i + 3 + 0) = uP ((i : ℤ) + 1) := by
        by_cases hlt : i + 1 < k
        · rw [show 3 * i + 3 + 0 = 3 * (i + 1) by omega, seq_u hlt]; push_cast; rfl
        · rw [seq_t (by omega)]; congr 1; push_cast; omega
      rw [hn]
      left
      simp only [orient, uP, vP, wP]
      refine ⟨by nlinarith, ?_, by nlinarith⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * k - 2 * i - 1)
          (by linarith : (0 : ℤ) ≤ k + r - 1),
        mul_pos (by linarith : (0 : ℤ) < 3 * k - 3 * i - 2)
          (by linarith : (0 : ℤ) < 3 * k + r - 2 - 2 * i)]
    · -- (c) and (e)
      have hik : i < k := by omega
      have hIK : (i : ℤ) + 1 ≤ k := by exact_mod_cast hik
      rw [show 3 * i + 3 + 1 - 3 = 3 * i + 1 by omega, show 3 * i + 3 + 1 - 2 = 3 * i + 2 by omega,
        show 3 * i + 3 + 1 - 1 = 3 * i + 3 by omega, seq_v hik, seq_w hik]
      have hu : seqP k r (3 * i + 3) = uP ((i : ℤ) + 1) := by
        by_cases hlt : i + 1 < k
        · rw [show 3 * i + 3 = 3 * (i + 1) by omega, seq_u hlt]; push_cast; rfl
        · rw [seq_t (by omega)]; congr 1; push_cast; omega
      rw [hu]
      by_cases hlt : i + 1 < k
      · -- (c): `v_{i+1}` strictly inside `v_i w_i u_{i+1}`
        have hIK2 : (i : ℤ) + 2 ≤ k := by exact_mod_cast hlt
        rw [show 3 * i + 3 + 1 = 3 * (i + 1) + 1 by omega, seq_v hlt]
        left
        simp only [orient, uP, vP, wP]
        push_cast
        refine ⟨by nlinarith, ?_, by nlinarith⟩
        nlinarith [mul_pos (by linarith : (0 : ℤ) < k - 1 - i)
          (by linarith : (0 : ℤ) < 11 * k + 5 * r - 9 - 6 * i)]
      · -- (e): `r = 2`, `u_{k+1}` strictly inside `v_{k-1} w_{k-1} u_k`
        have hki : (k : ℤ) = i + 1 := by omega
        have hr2 : (r : ℤ) = 2 := by omega
        rw [seq_t (by omega)]
        left
        simp only [orient, uP, vP, wP]
        push_cast
        rw [hki, hr2]
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · -- (d): `w_{i+1}` strictly inside `w_i u_{i+1} v_{i+1}`
      have hlt : i + 1 < k := by omega
      have hik : i < k := by omega
      have hIK2 : (i : ℤ) + 2 ≤ k := by exact_mod_cast hlt
      rw [show 3 * i + 3 + 2 - 3 = 3 * i + 2 by omega, show 3 * i + 3 + 2 - 2 = 3 * (i + 1) by omega,
        show 3 * i + 3 + 2 - 1 = 3 * (i + 1) + 1 by omega, show 3 * i + 3 + 2 = 3 * (i + 1) + 2 by omega,
        seq_w hik, seq_u hlt, seq_v hlt, seq_w hlt]
      left
      simp only [orient, uP, vP, wP]
      push_cast
      refine ⟨by nlinarith, ?_, by nlinarith⟩
      nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * k - 2 * i - 3)
          (by linarith : (0 : ℤ) < 3 * k - 3 * i - 5),
        mul_pos (by linarith : (0 : ℤ) < k + r) (by linarith : (0 : ℤ) < 2 * k - 2 * i - 3),
        mul_pos (by linarith : (0 : ℤ) < k + r) (by linarith : (0 : ℤ) < 3 * k - 3 * i - 5)]

/-- **Theorem 2 of the paper.** For every `n ≥ 3`, the placement `cpt n` of the proof is a
drawing of `P_n^3` with outer face `012` on the `n × (n + ⌊n/3⌋ - 1)` grid. -/
theorem theorem2 (n : ℕ) (hn : 3 ≤ n) :
    DrawingOuter012 n n (n + n / 3 - 1) (fun v => cpt n v.val) := by
  have hk : 1 ≤ n / 3 := by omega
  have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hN := seq_nested (n / 3) (n % 3) hk hr
  rw [e] at hN
  apply lemma5_nested_drawing hn hN
  intro j hj
  have := seq_grid (n / 3) (n % 3) j hk (by omega)
  omega

/-- **Theorem 2 of the paper, second sentence.** `P_n^3` has a drawing with outer face `012`
on a grid with `2n + ⌊n/3⌋ - 1` grid lines. -/
theorem theorem2_lines (n : ℕ) (hn : 3 ≤ n) :
    ∃ w h : ℕ, w + h = 2 * n + n / 3 - 1 ∧ ∃ pos : Fin n → Pt, DrawingOuter012 n w h pos :=
  ⟨n, n + n / 3 - 1, by omega, _, theorem2 n hn⟩

/-- The drawing of Theorem 2 stated with real segments. -/
theorem theorem2_geom (n : ℕ) (hn : 3 ≤ n) :
    IsDrawingGeom (P3adj n) n (n + n / 3 - 1) (fun v => cpt n v.val) :=
  (isDrawing_iff_geom (P3adj_irrefl n) (P3adj_symm n) _ _ _).1 (theorem2 n hn).1


/-! ## Part 4. Lemma 5, "only if" direction: a drawing with outer face `012` is nested -/

lemma OT_swap (a b c : RPt) : OT a c b = OT a b c := by
  ext z; simp only [OT, Set.mem_ofPred_eq]
  rw [orientR_anti c a, orientR_anti b c, orientR_anti a b]
  simp only [neg_pos, neg_lt_zero]; tauto

/-- A point with `or(a,b,u) = 0`, `or(b,c,u) ≥ 0`, `or(c,a,u) ≥ 0` (for a positively oriented
triangle `abc`) lies on the closed side `ab`. -/
lemma onside {a b c u : RPt} (hD : 0 < orientR a b c) (h0 : orientR a b u = 0)
    (h1 : 0 ≤ orientR b c u) (h2 : 0 ≤ orientR c a u) : u ∈ segment ℝ a b := by
  have s := orientR_sum a b c u
  have i1 : orientR b c u * a.1 + orientR c a u * b.1 + orientR a b u * c.1 =
      orientR a b c * u.1 := by unfold orientR; ring
  have i2 : orientR b c u * a.2 + orientR c a u * b.2 + orientR a b u * c.2 =
      orientR a b c * u.2 := by unfold orientR; ring
  rw [h0] at i1 i2 s
  have hD' := hD.ne'
  rw [mem_seg]
  refine ⟨orientR c a u / orientR a b c, div_nonneg h2 hD.le, (div_le_one hD).2 (by linarith),
    ?_, ?_⟩
  · have : orientR c a u / orientR a b c * (b.1 - a.1) = u.1 - a.1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hD']
      linear_combination i1 - a.1 * s
    linarith
  · have : orientR c a u / orientR a b c * (b.2 - a.2) = u.2 - a.2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hD']
      linear_combination i2 - a.2 * s
    linarith

/-- A segment from a point of a positively oriented open triangle to a point outside it meets
a closed side. -/
lemma exit_pos {x y w z q : RPt} (hD : 0 < orientR x y w) (hz : z ∈ OT x y w)
    (hq : q ∉ OT x y w) : ∃ u ∈ segment ℝ z q,
      u ∈ segment ℝ x y ∨ u ∈ segment ℝ y w ∨ u ∈ segment ℝ w x := by
  have sz := orientR_sum x y w z
  simp only [OT, Set.mem_ofPred_eq] at hz hq
  have hzp : 0 < orientR x y z ∧ 0 < orientR y w z ∧ 0 < orientR w x z := by
    rcases hz with h | ⟨h1, h2, h3⟩
    · exact h
    · exfalso; linarith
  obtain ⟨A1, A2, A3⟩ := hzp
  set B1 := orientR x y q
  set B2 := orientR y w q
  set B3 := orientR w x q
  have hB : B1 ≤ 0 ∨ B2 ≤ 0 ∨ B3 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact hq (Or.inl ⟨hc.1, hc.2.1, hc.2.2⟩)
  -- first parameter where one of the three orientations vanishes
  let T : ℝ → ℝ → ℝ := fun A B => if B ≤ 0 then A / (A - B) else 2
  have hT : ∀ A B, 0 < A → 0 < T A B ∧ (B ≤ 0 → T A B ≤ 1 ∧ A + T A B * (B - A) = 0) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → t ≤ T A B → 0 ≤ A + t * (B - A)) := by
    intro A B hA
    by_cases hb : B ≤ 0
    · have hAB : 0 < A - B := by linarith
      have e : T A B = A / (A - B) := by simp only [T, hb, ↓reduceIte]
      rw [e]
      refine ⟨div_pos hA hAB, fun _ => ⟨(div_le_one hAB).2 (by linarith), ?_⟩, ?_⟩
      · field_simp; ring
      · intro t h0 h1 ht
        rw [le_div_iff₀ hAB] at ht
        nlinarith
    · have e : T A B = 2 := by simp only [T, hb, ↓reduceIte]
      rw [e]
      refine ⟨by norm_num, fun h => absurd h hb, ?_⟩
      intro t h0 h1 _
      push Not at hb
      nlinarith
  obtain ⟨p1, q1, r1⟩ := hT _ B1 A1
  obtain ⟨p2, q2, r2⟩ := hT _ B2 A2
  obtain ⟨p3, q3, r3⟩ := hT _ B3 A3
  set t := min (T (orientR x y z) B1) (min (T (orientR y w z) B2) (T (orientR w x z) B3)) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]; exact le_min p1.le (le_min p2.le p3.le)
  have ht1 : t ≤ 1 := by
    rcases hB with h | h | h
    · exact (min_le_left _ _).trans (q1 h).1
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (q2 h).1)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (q3 h).1)
  have le1 : t ≤ T (orientR x y z) B1 := min_le_left _ _
  have le2 : t ≤ T (orientR y w z) B2 := (min_le_right _ _).trans (min_le_left _ _)
  have le3 : t ≤ T (orientR w x z) B3 := (min_le_right _ _).trans (min_le_right _ _)
  set u : RPt := (z.1 + t * (q.1 - z.1), z.2 + t * (q.2 - z.2)) with hu
  have e1 : ∀ a b : RPt, orientR a b u = orientR a b z + t * (orientR a b q - orientR a b z) := by
    intro a b; rw [orientR_seg (x := a) (y := b) (a := z) (b := q) (z := u) (t := t) rfl rfl]; ring
  have hseg : u ∈ segment ℝ z q := by
    rw [mem_seg]; exact ⟨t, ht0, ht1, rfl, rfl⟩
  have g1 : 0 ≤ orientR x y u := by rw [e1]; exact r1 t ht0 ht1 le1
  have g2 : 0 ≤ orientR y w u := by rw [e1]; exact r2 t ht0 ht1 le2
  have g3 : 0 ≤ orientR w x u := by rw [e1]; exact r3 t ht0 ht1 le3
  have hD2 : 0 < orientR y w x := by rw [orientR_cyc]; exact hD
  have hD3 : 0 < orientR w x y := by rw [orientR_cyc, orientR_cyc]; exact hD
  refine ⟨u, hseg, ?_⟩
  rcases min_choice (T (orientR x y z) B1) (min (T (orientR y w z) B2) (T (orientR w x z) B3))
    with hm | hm
  · have htt : t = T (orientR x y z) B1 := ht.trans hm
    have hb : B1 ≤ 0 := by
      by_contra hc
      have : T (orientR x y z) B1 = 2 := by simp only [T, hc, ↓reduceIte]
      linarith
    have z1 : orientR x y u = 0 := by rw [e1, htt]; exact (q1 hb).2
    exact Or.inl (onside hD z1 g2 g3)
  · rcases min_choice (T (orientR y w z) B2) (T (orientR w x z) B3) with hm' | hm'
    · have htt : t = T (orientR y w z) B2 := ht.trans (hm.trans hm')
      have hb : B2 ≤ 0 := by
        by_contra hc
        have : T (orientR y w z) B2 = 2 := by simp only [T, hc, ↓reduceIte]
        linarith
      have z2 : orientR y w u = 0 := by rw [e1, htt]; exact (q2 hb).2
      exact Or.inr (Or.inl (onside hD2 z2 g3 g1))
    · have htt : t = T (orientR w x z) B3 := ht.trans (hm.trans hm')
      have hb : B3 ≤ 0 := by
        by_contra hc
        have : T (orientR w x z) B3 = 2 := by simp only [T, hc, ↓reduceIte]
        linarith
      have z3 : orientR w x u = 0 := by rw [e1, htt]; exact (q3 hb).2
      exact Or.inr (Or.inr (onside hD3 z3 g1 g2))

/-- A segment from a point of an open triangle to a point outside it meets a closed side. -/
lemma exit_OT {x y w z q : RPt} (hz : z ∈ OT x y w) (hq : q ∉ OT x y w) :
    ∃ u ∈ segment ℝ z q, u ∈ segment ℝ x y ∨ u ∈ segment ℝ y w ∨ u ∈ segment ℝ w x := by
  have hne := (OT_orient_ne hz)
  have s := orientR_sum x y w z
  rcases lt_or_gt_of_ne (show orientR x y w ≠ 0 by
    intro h0
    simp only [OT, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> linarith) with hD | hD
  · rw [← OT_swap] at hz hq
    have hD' : 0 < orientR x w y := by
      have : orientR x w y = - orientR x y w := by unfold orientR; ring
      linarith
    obtain ⟨u, hu, h⟩ := exit_pos hD' hz hq
    refine ⟨u, hu, ?_⟩
    rcases h with h | h | h
    · rw [segment_symm] at h; exact Or.inr (Or.inr h)
    · rw [segment_symm] at h; exact Or.inr (Or.inl h)
    · rw [segment_symm] at h; exact Or.inl h
  · exact exit_pos hD hz hq

/-- An inner point `p` of the open triangle `abc` divides it into three open triangles and
three segments. -/
lemma split_pos {a b c p z : RPt} (hD : 0 < orientR a b c) (hp : p ∈ OT a b c)
    (hz : z ∈ OT a b c) :
    z ∈ OT p b c ∨ z ∈ OT a p c ∨ z ∈ OT a b p ∨
      z ∈ segment ℝ p a ∨ z ∈ segment ℝ p b ∨ z ∈ segment ℝ p c := by
  have sp := orientR_sum a b c p
  have sz := orientR_sum a b c z
  simp only [OT, Set.mem_ofPred_eq] at hp hz
  obtain ⟨α1, α2, α3⟩ : 0 < orientR a b p ∧ 0 < orientR b c p ∧ 0 < orientR c a p := by
    rcases hp with h | ⟨h1, h2, h3⟩
    · exact h
    · exfalso; linarith
  obtain ⟨z1, z2, z3⟩ : 0 < orientR a b z ∧ 0 < orientR b c z ∧ 0 < orientR c a z := by
    rcases hz with h | ⟨h1, h2, h3⟩
    · exact h
    · exfalso; linarith
  have idn : orientR b c p * orientR p a z + orientR c a p * orientR p b z +
      orientR a b p * orientR p c z = 0 := by unfold orientR; ring
  have k1 : orientR c p z = - orientR p c z := by unfold orientR; ring
  have k2 : orientR a p z = - orientR p a z := by unfold orientR; ring
  have k3 : orientR b p z = - orientR p b z := by unfold orientR; ring
  have F1 : 0 < orientR p b z → orientR p c z < 0 → z ∈ OT p b c := by
    intro h1 h2; left; exact ⟨h1, z2, by rw [k1]; linarith⟩
  have F2 : 0 < orientR p c z → orientR p a z < 0 → z ∈ OT a p c := by
    intro h1 h2; left; exact ⟨by rw [k2]; linarith, h1, z3⟩
  have F3 : 0 < orientR p a z → orientR p b z < 0 → z ∈ OT a b p := by
    intro h1 h2; left; exact ⟨z1, by rw [k3]; linarith, h1⟩
  have c1 : 0 < orientR p a b := by rw [← orientR_cyc]; exact α1
  have c2 : 0 < orientR p b c := by rw [← orientR_cyc]; exact α2
  have c3 : 0 < orientR p c a := by rw [← orientR_cyc]; exact α3
  have S1 : orientR p a z = 0 → orientR p b z ≤ 0 → z ∈ segment ℝ p a := by
    intro h1 h2; exact onside c1 h1 z1.le (by rw [k3]; linarith)
  have S2 : orientR p b z = 0 → orientR p c z ≤ 0 → z ∈ segment ℝ p b := by
    intro h1 h2; exact onside c2 h1 z2.le (by rw [k1]; linarith)
  have S3 : orientR p c z = 0 → orientR p a z ≤ 0 → z ∈ segment ℝ p c := by
    intro h1 h2; exact onside c3 h1 z3.le (by rw [k2]; linarith)
  rcases lt_trichotomy (orientR p a z) 0 with ha | ha | ha <;>
  rcases lt_trichotomy (orientR p b z) 0 with hb | hb | hb <;>
  rcases lt_trichotomy (orientR p c z) 0 with hc | hc | hc <;>
  first
    | exact Or.inl (F1 (by linarith) (by linarith))
    | exact Or.inr (Or.inl (F2 (by linarith) (by linarith)))
    | exact Or.inr (Or.inr (Or.inl (F3 (by linarith) (by linarith))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (S1 (by linarith) (by linarith)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (S2 (by linarith) (by linarith))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (S3 (by linarith) (by linarith))))))
    | (exfalso; have := mul_pos α2 ha; have := mul_pos α3 hb; have := mul_pos α1 hc; linarith)
    | (exfalso; have := mul_neg_of_pos_of_neg α2 ha; have := mul_neg_of_pos_of_neg α3 hb;
        have := mul_neg_of_pos_of_neg α1 hc; linarith)
    | (exfalso; nlinarith)

lemma split_OT {a b c p z : RPt} (hp : p ∈ OT a b c) (hz : z ∈ OT a b c) :
    z ∈ OT p b c ∨ z ∈ OT a p c ∨ z ∈ OT a b p ∨
      z ∈ segment ℝ p a ∨ z ∈ segment ℝ p b ∨ z ∈ segment ℝ p c := by
  have s := orientR_sum a b c p
  rcases lt_or_gt_of_ne (show orientR a b c ≠ 0 by
    intro h0
    have hp' := hp
    simp only [OT, Set.mem_ofPred_eq] at hp'
    rcases hp' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> linarith) with hD | hD
  · rw [← OT_swap] at hp hz
    have hD' : 0 < orientR a c b := by
      have : orientR a c b = - orientR a b c := by unfold orientR; ring
      linarith
    rcases split_pos hD' hp hz with h | h | h | h | h | h
    · left; rw [← OT_swap]; exact h
    · right; right; left; rw [← OT_swap]; exact h
    · right; left; rw [← OT_swap]; exact h
    · right; right; right; left; exact h
    · right; right; right; right; right; exact h
    · right; right; right; right; left; exact h
  · exact split_pos hD hp hz

/-- **Lemma 5 of the paper, "only if" direction.** In every drawing of `P_n^3` with outer face
`012`, the points `p_0, ..., p_{n-1}` of the vertices form a nested sequence. -/
theorem lemma5_drawing_nested {n w h : ℕ} (hn : 3 ≤ n) {pos : Fin n → Pt}
    (hD : DrawingOuter012 n w h pos) :
    Nested n (fun j => if hj : j < n then pos ⟨j, hj⟩ else (0, 0)) := by
  set p : ℕ → Pt := fun j => if hj : j < n then pos ⟨j, hj⟩ else (0, 0) with hpdef
  have hp : ∀ j (hj : j < n), p j = pos ⟨j, hj⟩ := fun j hj => by
    simp only [hpdef, hj, ↓reduceDIte]
  have hG := (isDrawing_iff_geom (P3adj_irrefl n) (P3adj_symm n) w h pos).1 hD.1
  obtain ⟨-, gx, gy, g4, g5⟩ := hG
  let q : ℕ → RPt := fun j => toR (p j)
  -- the planarity conditions on natural-number indices
  have G4 : ∀ u v t, u < n → v < n → t < n → A3 u v → q t ∈ segment ℝ (q u) (q v) →
      t = u ∨ t = v := by
    intro u v t hu hv ht huv hs
    simp only [q, hp u hu, hp v hv, hp t ht] at hs
    rcases g4 ⟨u, hu⟩ ⟨v, hv⟩ ⟨t, ht⟩ huv hs with e | e
    · exact Or.inl (congrArg Fin.val e)
    · exact Or.inr (congrArg Fin.val e)
  have G5 : ∀ a b c d, a < n → b < n → c < n → d < n → A3 a b → A3 c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → ∀ z, z ∈ segment ℝ (q a) (q b) →
      z ∉ segment ℝ (q c) (q d) := by
    intro a b c d ha hb hc hd hab hcd n1 n2 n3 n4 z h1 h2
    simp only [q, hp a ha, hp b hb, hp c hc, hp d hd] at h1 h2
    obtain ⟨v, hv1, hv2, -⟩ := g5 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hab hcd
      (by rintro (⟨e, -⟩ | ⟨e, -⟩) <;> simp only [Fin.mk.injEq] at e <;> omega) z h1 h2
    rcases hv1 with rfl | rfl <;> rcases hv2 with e | e <;> simp only [Fin.mk.injEq] at e <;>
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rw [hp i hi, hp j hj]
    exact gx ⟨i, hi⟩ ⟨j, hj⟩ (by simp only [ne_eq, Fin.mk.injEq]; exact hij)
  · intro i j hi hj hij
    rw [hp i hi, hp j hj]
    exact gy ⟨i, hi⟩ ⟨j, hj⟩ (by simp only [ne_eq, Fin.mk.injEq]; exact hij)
  · -- `p_0, p_1, p_2` are not collinear: the middle one in `x` would lie on the other side
    intro h0
    have hx : ∀ i j, i < 3 → j < 3 → i ≠ j → (q i).1 ≠ (q j).1 := by
      intro i j hi hj hij
      simp only [q, toR, hp i (by omega), hp j (by omega)]
      exact_mod_cast gx ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp only [ne_eq, Fin.mk.injEq]; exact hij)
    have hR : orientR (q 0) (q 1) (q 2) = 0 := by
      simp only [q, orientR_toR]; exact_mod_cast h0
    have r1 : orientR (q 1) (q 2) (q 0) = 0 := by rw [orientR_cyc]; exact hR
    have r2 : orientR (q 2) (q 0) (q 1) = 0 := by rw [orientR_cyc, orientR_cyc]; exact hR
    have a01 : A3 0 1 := by unfold A3; omega
    have a12 : A3 1 2 := by unfold A3; omega
    have a20 : A3 2 0 := by unfold A3; omega
    have x01 := hx 0 1 (by omega) (by omega) (by omega)
    have x12 := hx 1 2 (by omega) (by omega) (by omega)
    have x02 := hx 0 2 (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne x01 with h01 | h01 <;> rcases lt_or_gt_of_ne x12 with h12 | h12 <;>
      rcases lt_or_gt_of_ne x02 with h02 | h02
    all_goals first
      | (exfalso; linarith)
      | (have := G4 0 1 2 (by omega) (by omega) (by omega) a01
          (mem_seg_of_collinear x01 hR (by rw [min_le_iff]; first | (left; linarith) | (right; linarith))
            (by rw [le_max_iff]; first | (left; linarith) | (right; linarith))); omega)
      | (have := G4 1 2 0 (by omega) (by omega) (by omega) a12
          (mem_seg_of_collinear x12 r1 (by rw [min_le_iff]; first | (left; linarith) | (right; linarith))
            (by rw [le_max_iff]; first | (left; linarith) | (right; linarith))); omega)
      | (have := G4 2 0 1 (by omega) (by omega) (by omega) a20
          (mem_seg_of_collinear (Ne.symm x02) r2
            (by rw [min_le_iff]; first | (left; linarith) | (right; linarith))
            (by rw [le_max_iff]; first | (left; linarith) | (right; linarith))); omega)
  · -- `p_j` is strictly inside `p_{j-3} p_{j-2} p_{j-1}`, by induction on `j`
    have key : ∀ m, m + 3 < n → q (m + 3) ∈ OT (q m) (q (m + 1)) (q (m + 2)) := by
      intro m
      induction m with
      | zero =>
        intro h3
        have := hD.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, h3⟩ rfl rfl rfl (le_refl 3)
        rw [strictIn_iff] at this
        simpa only [q, zero_add, hp 0 (by omega), hp 1 (by omega), hp 2 (by omega), hp 3 h3]
          using this
      | succ m ih =>
        intro hm
        have hP := ih (by omega)
        have A : ∀ x y, x ≠ y → x ≤ y + 3 → y ≤ x + 3 → A3 x y := fun x y h1 h2 h3 => ⟨h1, h2, h3⟩
        -- an edge at `m + 4` cannot meet a side of a triangle of `m, ..., m + 3`
        have nomeet : ∀ e a b, m + 1 ≤ e → e ≤ m + 3 → a ≤ m + 3 → b ≤ m + 3 → m ≤ a → m ≤ b →
            A3 a b → a ≠ e → b ≠ e → ∀ u, u ∈ segment ℝ (q (m + 4)) (q e) →
            u ∉ segment ℝ (q a) (q b) := by
          intro e a b h1 h2 h3 h4 h5 h6 hab hae hbe u hu
          refine G5 (m + 4) e a b (by omega) (by omega) (by omega) (by omega)
            (A _ _ (by omega) (by omega) (by omega)) hab (by omega) (by omega) (Ne.symm hae)
            (Ne.symm hbe) u hu
        show q (m + 4) ∈ OT (q (m + 1)) (q (m + 2)) (q (m + 3))
        by_cases hz : q (m + 4) ∈ OT (q m) (q (m + 1)) (q (m + 2))
        · rcases split_OT hP hz with h | h | h | h | h | h
          · rw [OT_rot]; exact h
          · -- `m+4` is in the triangle `m, m+3, m+2`; its neighbour `m+1` is not
            exfalso
            have hb : q (m + 1) ∉ OT (q m) (q (m + 3)) (q (m + 2)) := fun h' =>
              corner_not_OT (Or.inr (Or.inl rfl)) ((OT_sub3 hP).2.1 h')
            obtain ⟨u, hu, hs⟩ := exit_OT h hb
            rcases hs with hs | hs | hs
            · exact nomeet (m + 1) m (m + 3) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
            · exact nomeet (m + 1) (m + 3) (m + 2) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
            · exact nomeet (m + 1) (m + 2) m (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
          · -- `m+4` is in the triangle `m, m+1, m+3`; its neighbour `m+2` is not
            exfalso
            have hc : q (m + 2) ∉ OT (q m) (q (m + 1)) (q (m + 3)) := fun h' =>
              corner_not_OT (Or.inr (Or.inr rfl)) ((OT_sub3 hP).2.2 h')
            obtain ⟨u, hu, hs⟩ := exit_OT h hc
            rcases hs with hs | hs | hs
            · exact nomeet (m + 2) m (m + 1) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
            · exact nomeet (m + 2) (m + 1) (m + 3) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
            · exact nomeet (m + 2) (m + 3) m (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
                (by omega) u hu hs
          · exfalso
            have := G4 (m + 3) m (m + 4) (by omega) (by omega) (by omega)
              (A _ _ (by omega) (by omega) (by omega)) h
            omega
          · exfalso
            have := G4 (m + 3) (m + 1) (m + 4) (by omega) (by omega) (by omega)
              (A _ _ (by omega) (by omega) (by omega)) h
            omega
          · exfalso
            have := G4 (m + 3) (m + 2) (m + 4) (by omega) (by omega) (by omega)
              (A _ _ (by omega) (by omega) (by omega)) h
            omega
        · -- `m+4` is outside the triangle `m, m+1, m+2`, its neighbour `m+3` inside
          exfalso
          obtain ⟨u, hu, hs⟩ := exit_OT hP hz
          rw [segment_symm] at hu
          rcases hs with hs | hs | hs
          · exact nomeet (m + 3) m (m + 1) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
              (by omega) u hu hs
          · exact nomeet (m + 3) (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
              (by omega) u hu hs
          · exact nomeet (m + 3) (m + 2) m (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (A _ _ (by omega) (by omega) (by omega)) (by omega)
              (by omega) u hu hs
    intro j h3 hj
    have := key (j - 3) (by omega)
    rw [show j - 3 + 1 = j - 2 by omega, show j - 3 + 2 = j - 1 by omega,
      show j - 3 + 3 = j by omega] at this
    exact (strictIn_iff _ _ _ _).2 this

/-- **Lemma 5 of the paper.** A placement of the vertices of `P_n^3` on the `w × h` grid is a
drawing with outer face `012` if and only if the sequence of its points is nested. -/
theorem lemma5 {n w h : ℕ} (hn : 3 ≤ n) (pos : Fin n → Pt) :
    DrawingOuter012 n w h pos ↔
      (Nested n (fun j => if hj : j < n then pos ⟨j, hj⟩ else (0, 0)) ∧
        ∀ v, 0 ≤ (pos v).1 ∧ (pos v).1 < w ∧ 0 ≤ (pos v).2 ∧ (pos v).2 < h) := by
  constructor
  · intro hD
    exact ⟨lemma5_drawing_nested hn hD, hD.1.1⟩
  · rintro ⟨hN, hg⟩
    have := lemma5_nested_drawing hn hN (w := w) (h := h) (fun j hj => by
      simp only [hj, ↓reduceDIte]; exact hg ⟨j, hj⟩)
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using this

/-! ## Part 5. Lower bounds: a verified exhaustive search

The search places the vertices `0, 1, 2, ...` of `P_n^3` one at a time on the `w × h` grid. By
Lemma 5 every drawing with outer face `012` is a nested sequence, and after reflections and a
translation one of the corners `0, 1, 2` is at `(0,0)` (`normalize`). `search_of_drawing` shows
that from every drawing the search succeeds; the kernel evaluations of Part 6 show that it fails
on the grids in question. -/


/-- A drawing of a graph with `n` vertices needs at least `n` columns and `n` rows. -/
lemma n_le {n : ℕ} {adj : Fin n → Fin n → Prop} {w h : ℕ} {pos : Fin n → Pt}
    (hD : IsDrawing adj w h pos) : n ≤ w ∧ n ≤ h := by
  obtain ⟨h1, h2, h3, -⟩ := hD
  constructor
  · have hinj : Function.Injective (fun v : Fin n => (⟨(pos v).1.toNat, by
        have := h1 v; omega⟩ : Fin w)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h2 u v hne; have := h1 u; have := h1 v
      omega
    simpa using Fintype.card_le_of_injective _ hinj
  · have hinj : Function.Injective (fun v : Fin n => (⟨(pos v).2.toNat, by
        have := h1 v; omega⟩ : Fin h)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h3 u v hne; have := h1 u; have := h1 v
      omega
    simpa using Fintype.card_le_of_injective _ hinj

/-- The planarity conditions are preserved by any map `F` of the plane that preserves
`orient`, `OnSeg` and `Overlap`. -/
lemma planar_map_pos {V : Type} {adj : V → V → Prop} {pos : V → Pt} (F : Pt → Pt)
    (hO : ∀ a b c, orient (F a) (F b) (F c) = orient a b c)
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
    simp only [hO, hS]
  refine ⟨fun u v t e n1 n2 => ?_, fun a b c d e f n1 n2 n3 n4 => ?_, fun a b d e f n => ?_⟩
  · rw [hS]; exact h4 u v t e n1 n2
  · rw [hM]; exact h5 a b c d e f n1 n2 n3 n4
  · rw [hV]; exact h6 a b d e f n

/-- translation by `-s` -/
def shift (s : Pt) (a : Pt) : Pt := (a.1 - s.1, a.2 - s.2)

lemma IsDrawing.shift {V : Type} {adj : V → V → Prop} {w h : ℕ} {pos : V → Pt}
    (hD : IsDrawing adj w h pos) (s : Pt) (hs : ∀ v, s.1 ≤ (pos v).1 ∧ s.2 ≤ (pos v).2)
    (hs0 : 0 ≤ s.1 ∧ 0 ≤ s.2) : IsDrawing adj w h (fun v => Grid.shift s (pos v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
  have hO : ∀ a b c, orient (Grid.shift s a) (Grid.shift s b) (Grid.shift s c) = orient a b c := by
    intro a b c; simp only [orient, Grid.shift]; ring
  have hS : ∀ a b p, OnSeg (Grid.shift s a) (Grid.shift s b) (Grid.shift s p) ↔ OnSeg a b p := by
    intro a b p
    unfold OnSeg
    rw [hO]
    simp only [Grid.shift, min_le_iff, le_max_iff]
    omega
  have hV : ∀ a b d, Overlap (Grid.shift s a) (Grid.shift s b) (Grid.shift s d) ↔ Overlap a b d := by
    intro a b d
    unfold Overlap
    rw [hO]
    simp only [Grid.shift, sub_sub_sub_cancel_right]
  obtain ⟨g4, g5, g6⟩ := planar_map_pos (Grid.shift s) hO hS hV h4 h5 h6
  refine ⟨fun v => ?_, fun u v huv => ?_, fun u v huv => ?_, g4, g5, g6⟩
  · have := h1 v; have := hs v; simp only [Grid.shift]; omega
  · have := h2 u v huv; simp only [Grid.shift]; omega
  · have := h3 u v huv; simp only [Grid.shift]; omega

lemma strictIn_map_neg {F : Pt → Pt} (hO : ∀ a b c, orient (F a) (F b) (F c) = - orient a b c)
    (a b c q : Pt) : StrictIn (F a) (F b) (F c) (F q) ↔ StrictIn a b c q := by
  simp only [StrictIn, hO, neg_pos, neg_lt_zero]; tauto

lemma strictIn_map_pos {F : Pt → Pt} (hO : ∀ a b c, orient (F a) (F b) (F c) = orient a b c)
    (a b c q : Pt) : StrictIn (F a) (F b) (F c) (F q) ↔ StrictIn a b c q := by
  simp only [StrictIn, hO]

/-- A point strictly inside a triangle lies in the bounding box of its corners. -/
lemma strictIn_box {a b c q : Pt} (h : StrictIn a b c q) :
    min (min a.1 b.1) c.1 ≤ q.1 ∧ q.1 ≤ max (max a.1 b.1) c.1 ∧
    min (min a.2 b.2) c.2 ≤ q.2 ∧ q.2 ≤ max (max a.2 b.2) c.2 := by
  have i1 : orient b c q * a.1 + orient c a q * b.1 + orient a b q * c.1 =
      (orient b c q + orient c a q + orient a b q) * q.1 := by unfold orient; ring
  have i2 : orient b c q * a.2 + orient c a q * b.2 + orient a b q * c.2 =
      (orient b c q + orient c a q + orient a b q) * q.2 := by unfold orient; ring
  have m1 : min (min a.1 b.1) c.1 ≤ a.1 ∧ min (min a.1 b.1) c.1 ≤ b.1 ∧
      min (min a.1 b.1) c.1 ≤ c.1 := by omega
  have m2 : a.1 ≤ max (max a.1 b.1) c.1 ∧ b.1 ≤ max (max a.1 b.1) c.1 ∧
      c.1 ≤ max (max a.1 b.1) c.1 := by omega
  have m3 : min (min a.2 b.2) c.2 ≤ a.2 ∧ min (min a.2 b.2) c.2 ≤ b.2 ∧
      min (min a.2 b.2) c.2 ≤ c.2 := by omega
  have m4 : a.2 ≤ max (max a.2 b.2) c.2 ∧ b.2 ≤ max (max a.2 b.2) c.2 ∧
      c.2 ≤ max (max a.2 b.2) c.2 := by omega
  set A := orient b c q
  set B := orient c a q
  set C := orient a b q
  rcases h with ⟨hC, hA, hB⟩ | ⟨hC, hA, hB⟩
  · have hs : 0 < A + B + C := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hA.le (sub_nonneg.2 m1.1), mul_nonneg hB.le (sub_nonneg.2 m1.2.1),
        mul_nonneg hC.le (sub_nonneg.2 m1.2.2)]
    · nlinarith [mul_nonneg hA.le (sub_nonneg.2 m2.1), mul_nonneg hB.le (sub_nonneg.2 m2.2.1),
        mul_nonneg hC.le (sub_nonneg.2 m2.2.2)]
    · nlinarith [mul_nonneg hA.le (sub_nonneg.2 m3.1), mul_nonneg hB.le (sub_nonneg.2 m3.2.1),
        mul_nonneg hC.le (sub_nonneg.2 m3.2.2)]
    · nlinarith [mul_nonneg hA.le (sub_nonneg.2 m4.1), mul_nonneg hB.le (sub_nonneg.2 m4.2.1),
        mul_nonneg hC.le (sub_nonneg.2 m4.2.2)]
  · have hs : A + B + C < 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.2 m1.1),
        mul_nonpos_of_nonpos_of_nonneg hB.le (sub_nonneg.2 m1.2.1),
        mul_nonpos_of_nonpos_of_nonneg hC.le (sub_nonneg.2 m1.2.2)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.2 m2.1),
        mul_nonpos_of_nonpos_of_nonneg hB.le (sub_nonneg.2 m2.2.1),
        mul_nonpos_of_nonpos_of_nonneg hC.le (sub_nonneg.2 m2.2.2)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.2 m3.1),
        mul_nonpos_of_nonpos_of_nonneg hB.le (sub_nonneg.2 m3.2.1),
        mul_nonpos_of_nonpos_of_nonneg hC.le (sub_nonneg.2 m3.2.2)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.2 m4.1),
        mul_nonpos_of_nonpos_of_nonneg hB.le (sub_nonneg.2 m4.2.1),
        mul_nonpos_of_nonpos_of_nonneg hC.le (sub_nonneg.2 m4.2.2)]

section Normalize

variable {n w h : ℕ}

/-- the corners `0, 1, 2` -/
def c0 (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
def c1 (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩
def c2 (hn : 3 ≤ n) : Fin n := ⟨2, by omega⟩

lemma outer_of (hn : 3 ≤ n) {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) (v : Fin n)
    (hv : 3 ≤ v.val) : StrictIn (pos (c0 hn)) (pos (c1 hn)) (pos (c2 hn)) (pos v) :=
  hD.2 _ _ _ v rfl rfl rfl hv

/-- Every vertex lies in the bounding box of the three corners. -/
lemma box_all (hn : 3 ≤ n) {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) (v : Fin n) :
    min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ≤ (pos v).1 ∧
    (pos v).1 ≤ max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∧
    min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ≤ (pos v).2 ∧
    (pos v).2 ≤ max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 := by
  by_cases hv : 3 ≤ v.val
  · exact strictIn_box (outer_of hn hD v hv)
  · have hv3 : v.val < 3 := by omega
    have : v = c0 hn ∨ v = c1 hn ∨ v = c2 hn := by
      simp only [c0, c1, c2, Fin.ext_iff]; omega
    rcases this with rfl | rfl | rfl <;> omega

lemma DrawingOuter012.flipX {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) :
    DrawingOuter012 n w h (fun v => Grid.flipX (w - 1) (pos v)) := by
  refine ⟨hD.1.flipX, fun a b c v ha hb hc hv => ?_⟩
  have hO : ∀ a b c, orient (Grid.flipX (w - 1) a) (Grid.flipX (w - 1) b)
      (Grid.flipX (w - 1) c) = - orient a b c := by
    intro a b c; simp only [orient, Grid.flipX]; ring
  exact (strictIn_map_neg hO _ _ _ _).2 (hD.2 a b c v ha hb hc hv)

lemma DrawingOuter012.flipY {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) :
    DrawingOuter012 n w h (fun v => Grid.flipY (h - 1) (pos v)) := by
  refine ⟨hD.1.flipY, fun a b c v ha hb hc hv => ?_⟩
  have hO : ∀ a b c, orient (Grid.flipY (h - 1) a) (Grid.flipY (h - 1) b)
      (Grid.flipY (h - 1) c) = - orient a b c := by
    intro a b c; simp only [orient, Grid.flipY]; ring
  exact (strictIn_map_neg hO _ _ _ _).2 (hD.2 a b c v ha hb hc hv)

lemma DrawingOuter012.swap {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) :
    DrawingOuter012 n h w (fun v => Prod.swap (pos v)) := by
  refine ⟨hD.1.swap, fun a b c v ha hb hc hv => ?_⟩
  have hO : ∀ a b c : Pt, orient a.swap b.swap c.swap = - orient a b c := by
    intro a b c; simp only [orient, Prod.fst_swap, Prod.snd_swap]; ring
  exact (strictIn_map_neg hO _ _ _ _).2 (hD.2 a b c v ha hb hc hv)

lemma DrawingOuter012.shift {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) (s : Pt)
    (hs : ∀ v, s.1 ≤ (pos v).1 ∧ s.2 ≤ (pos v).2) (hs0 : 0 ≤ s.1 ∧ 0 ≤ s.2) :
    DrawingOuter012 n w h (fun v => Grid.shift s (pos v)) := by
  refine ⟨hD.1.shift s hs hs0, fun a b c v ha hb hc hv => ?_⟩
  have hO : ∀ a b c, orient (Grid.shift s a) (Grid.shift s b) (Grid.shift s c) = orient a b c := by
    intro a b c; simp only [orient, Grid.shift]; ring
  exact (strictIn_map_pos hO _ _ _ _).2 (hD.2 a b c v ha hb hc hv)

/-- After reflections and a translation, one of the corners is at `(0,0)`. -/
lemma normalize (hn : 3 ≤ n) {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) :
    ∃ pos' : Fin n → Pt, ∃ c : Fin n, c.val < 3 ∧ DrawingOuter012 n w h pos' ∧ pos' c = (0, 0) := by
  -- a corner that is extreme in `x` and in `y` among the corners
  have hx01 := hD.1.2.1 (c0 hn) (c1 hn) (by simp [c0, c1])
  have hx02 := hD.1.2.1 (c0 hn) (c2 hn) (by simp [c0, c2])
  have hx12 := hD.1.2.1 (c1 hn) (c2 hn) (by simp [c1, c2])
  have hy01 := hD.1.2.2.1 (c0 hn) (c1 hn) (by simp [c0, c1])
  have hy02 := hD.1.2.2.1 (c0 hn) (c2 hn) (by simp [c0, c2])
  have hy12 := hD.1.2.2.1 (c1 hn) (c2 hn) (by simp [c1, c2])
  have hbox := box_all hn hD
  -- Step 1: for a corner `c` that is extreme in both coordinates, finish.
  have finish : ∀ c : Fin n, c.val < 3 →
      ((∀ v, (pos c).1 ≤ (pos v).1) ∨ (∀ v, (pos v).1 ≤ (pos c).1)) →
      ((∀ v, (pos c).2 ≤ (pos v).2) ∨ (∀ v, (pos v).2 ≤ (pos c).2)) →
      ∃ pos' : Fin n → Pt, ∃ c : Fin n, c.val < 3 ∧ DrawingOuter012 n w h pos' ∧
        pos' c = (0, 0) := by
    intro c hc hcx hcy
    -- make `c` minimal in `x`
    obtain ⟨p1, hD1, hx1, hy1⟩ : ∃ p1 : Fin n → Pt, DrawingOuter012 n w h p1 ∧
        (∀ v, (p1 c).1 ≤ (p1 v).1) ∧
        ((∀ v, (p1 c).2 ≤ (p1 v).2) ∨ (∀ v, (p1 v).2 ≤ (p1 c).2)) := by
      rcases hcx with hcx | hcx
      · exact ⟨pos, hD, hcx, hcy⟩
      · refine ⟨_, hD.flipX, fun v => ?_, ?_⟩
        · have := hcx v; simp only [Grid.flipX]; omega
        · simpa only [Grid.flipX] using hcy
    -- make `c` minimal in `y`
    obtain ⟨p2, hD2, hx2, hy2⟩ : ∃ p2 : Fin n → Pt, DrawingOuter012 n w h p2 ∧
        (∀ v, (p2 c).1 ≤ (p2 v).1) ∧ (∀ v, (p2 c).2 ≤ (p2 v).2) := by
      rcases hy1 with hy1 | hy1
      · exact ⟨p1, hD1, hx1, hy1⟩
      · refine ⟨_, hD1.flipY, ?_, fun v => ?_⟩
        · simpa only [Grid.flipY] using hx1
        · have := hy1 v; simp only [Grid.flipY]; omega
    have g := hD2.1.1 c
    refine ⟨_, c, hc, hD2.shift (p2 c) (fun v => ⟨hx2 v, hy2 v⟩) ⟨g.1, g.2.2.1⟩, ?_⟩
    simp only [Grid.shift, sub_self]
  -- Step 2: such a corner exists.
  have key : ∀ c : Fin n, c = c0 hn ∨ c = c1 hn ∨ c = c2 hn →
      ((pos c).1 = min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∨
        (pos c).1 = max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1) →
      ((pos c).2 = min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ∨
        (pos c).2 = max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2) →
      ∃ pos' : Fin n → Pt, ∃ c : Fin n, c.val < 3 ∧ DrawingOuter012 n w h pos' ∧
        pos' c = (0, 0) := by
    intro c hc ex ey
    have hc3 : c.val < 3 := by rcases hc with rfl | rfl | rfl <;> simp [c0, c1, c2]
    apply finish c hc3
    · rcases ex with e | e
      · left; intro v; have := hbox v; omega
      · right; intro v; have := hbox v; omega
    · rcases ey with e | e
      · left; intro v; have := hbox v; omega
      · right; intro v; have := hbox v; omega
  have : ((pos (c0 hn)).1 = min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∨
        (pos (c0 hn)).1 = max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1) ∧
      ((pos (c0 hn)).2 = min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ∨
        (pos (c0 hn)).2 = max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2) ∨
      ((pos (c1 hn)).1 = min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∨
        (pos (c1 hn)).1 = max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1) ∧
      ((pos (c1 hn)).2 = min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ∨
        (pos (c1 hn)).2 = max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2) ∨
      ((pos (c2 hn)).1 = min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∨
        (pos (c2 hn)).1 = max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1) ∧
      ((pos (c2 hn)).2 = min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ∨
        (pos (c2 hn)).2 = max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2) := by
    omega
  rcases this with ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩
  · exact key _ (Or.inl rfl) ex ey
  · exact key _ (Or.inr (Or.inl rfl)) ex ey
  · exact key _ (Or.inr (Or.inr rfl)) ex ey

/-- The corners span at least `n` columns and `n` rows. -/
lemma span (hn : 3 ≤ n) {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos) :
    (n : ℤ) - 1 + min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ≤
      max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1 ∧
    (n : ℤ) - 1 + min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 ≤
      max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2 := by
  have hbox := box_all hn hD
  obtain ⟨-, h2, h3, -⟩ := hD.1
  set m1 := min (min (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1
  set M1 := max (max (pos (c0 hn)).1 (pos (c1 hn)).1) (pos (c2 hn)).1
  set m2 := min (min (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2
  set M2 := max (max (pos (c0 hn)).2 (pos (c1 hn)).2) (pos (c2 hn)).2
  constructor
  · have hinj : Function.Injective (fun v : Fin n => (⟨((pos v).1 - m1).toNat, by
        have := hbox v; omega⟩ : Fin (M1 - m1 + 1).toNat)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h2 u v hne; have := hbox u; have := hbox v
      omega
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  · have hinj : Function.Injective (fun v : Fin n => (⟨((pos v).2 - m2).toNat, by
        have := hbox v; omega⟩ : Fin (M2 - m2 + 1).toNat)) := by
      intro u v huv
      by_contra hne
      have e := congrArg Fin.val huv
      simp only at e
      have := h3 u v hne; have := hbox u; have := hbox v
      omega
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega

end Normalize


/-! ### The search -/

/-- placed vertices `(index, point)`, the most recent first -/
abbrev Acc := List (ℕ × (ℕ × ℕ))

def oriP (a b q : ℕ × ℕ) : ℕ := oriN a.1 a.2 b.1 b.2 q.1 q.2

/-- `q` strictly inside `abc`, by sign codes -/
def inB (a b c q : ℕ × ℕ) : Bool :=
  (Nat.beq (oriP a b q) 2 && Nat.beq (oriP b c q) 2 && Nat.beq (oriP c a q) 2) ||
  (Nat.beq (oriP a b q) 0 && Nat.beq (oriP b c q) 0 && Nat.beq (oriP c a q) 0)

/-- membership in a list of natural numbers -/
def memB : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: l, x => Nat.beq a x || memB l x

/-- the number of `x` with `lo ≤ x ≤ hi` that are not in `used` -/
def freeCount (lo hi : ℕ) (used : List ℕ) : ℕ :=
  ((List.range (hi + 1)).filter (fun x => Nat.ble lo x && !(memB used x))).length

/-- vertex `j ≥ 3` lies strictly inside the triangle of `j-3, j-2, j-1` -/
def lastIn (acc : Acc) (q : ℕ × ℕ) : Bool :=
  match acc with
  | (_, c) :: (_, b) :: (_, a) :: _ => inB a b c q
  | _ => true

/-- for vertex `2`: the three corners span at least `n` columns and `n` rows -/
def spanOK (n : ℕ) (acc : Acc) (q : ℕ × ℕ) : Bool :=
  match acc with
  | [(_, b), (_, a)] =>
      Nat.ble (n - 1 + min (min a.1 b.1) q.1) (max (max a.1 b.1) q.1) &&
      Nat.ble (n - 1 + min (min a.2 b.2) q.2) (max (max a.2 b.2) q.2)
  | _ => true

/-- after placing vertex `j ≥ 2`: the bounding box of the triangle of `j-2, j-1, j` has enough
free columns and free rows for the `n - j - 1` remaining vertices -/
def countOK (n j : ℕ) (acc : Acc) (q : ℕ × ℕ) : Bool :=
  match acc with
  | (_, b) :: (_, a) :: _ =>
      Nat.ble (n - j - 1) (freeCount (min (min a.1 b.1) q.1) (max (max a.1 b.1) q.1)
        (q.1 :: acc.map (fun e => e.2.1))) &&
      Nat.ble (n - j - 1) (freeCount (min (min a.2 b.2) q.2) (max (max a.2 b.2) q.2)
        (q.2 :: acc.map (fun e => e.2.2)))
  | _ => true

/-- The tests for placing vertex `j` at `q`: vertex `c` at `(0,0)`, distinct columns and rows,
the corner span, the nesting condition, and the count of free columns and rows. -/
def chk (n c j : ℕ) (acc : Acc) (q : ℕ × ℕ) : Bool :=
  (!(Nat.beq j c) || (Nat.beq q.1 0 && Nat.beq q.2 0)) &&
  acc.all (fun e => neq e.2.1 q.1 && neq e.2.2 q.2) &&
  spanOK n acc q && lastIn acc q && countOK n j acc q

def searchY (n h c j : ℕ) (rest : Acc → Bool) (acc : Acc) (x : ℕ) : Bool :=
  (List.range h).any fun y => chk n c j acc (x, y) && rest ((j, (x, y)) :: acc)

/-- `search n w h c m j acc`: can the placement `acc` of `0, ..., j-1` be extended by `m` more
vertices, each passing `chk`, on the `w × h` grid? -/
def search (n w h c : ℕ) : ℕ → ℕ → Acc → Bool
  | 0, _, _ => true
  | m + 1, j, acc => (List.range w).any fun x => searchY n h c j (search n w h c m (j + 1)) acc x

/-! ### Completeness of the search -/

def accOf (P : ℕ → ℕ × ℕ) : ℕ → Acc
  | 0 => []
  | j + 1 => (j, P j) :: accOf P j

lemma mem_accOf {P : ℕ → ℕ × ℕ} {j i : ℕ} {q : ℕ × ℕ} :
    (i, q) ∈ accOf P j ↔ i < j ∧ q = P i := by
  induction j with
  | zero => simp [accOf]
  | succ j ih =>
    simp only [accOf, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, rfl⟩
    · rintro ⟨h, rfl⟩
      by_cases e : i = j
      · left; exact ⟨e, by rw [e]⟩
      · right; exact ⟨by omega, rfl⟩

lemma memB_iff (l : List ℕ) (x : ℕ) : memB l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons a l ih =>
    simp only [memB, Bool.or_eq_true, ih, List.mem_cons, Nat.beq_eq]
    constructor <;> rintro (h | h) <;> first | (left; exact h.symm) | (right; exact h)

lemma le_freeCount {lo hi : ℕ} {used : List ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x ∉ used) : S.card ≤ freeCount lo hi used := by
  unfold freeCount
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hS x hx
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', h1, true_and]
  rw [← Bool.not_eq_true, memB_iff]
  exact h3

lemma chk_complete (n c j : ℕ) (P : ℕ → ℕ × ℕ)
    (hrc : ∀ t, t < j → (P t).1 ≠ (P j).1 ∧ (P t).2 ≠ (P j).2)
    (hc : j = c → P j = (0, 0))
    (hsp : j = 2 → n - 1 + min (min (P 0).1 (P 1).1) (P 2).1 ≤ max (max (P 0).1 (P 1).1) (P 2).1 ∧
      n - 1 + min (min (P 0).2 (P 1).2) (P 2).2 ≤ max (max (P 0).2 (P 1).2) (P 2).2)
    (hin : ∀ k, j = k + 3 → inB (P k) (P (k + 1)) (P (k + 2)) (P (k + 3)) = true)
    (hcnt : countOK n j (accOf P j) (P j) = true) :
    chk n c j (accOf P j) (P j) = true := by
  have hS : spanOK n (accOf P j) (P j) = true := by
    match j, hsp with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, hsp =>
      obtain ⟨s1, s2⟩ := hsp rfl
      show (Nat.ble _ _ && Nat.ble _ _) = true
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨s1, s2⟩
    | k + 3, _ => rfl
  have hL : lastIn (accOf P j) (P j) = true := by
    match j, hin with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, hin => exact hin k rfl
  unfold chk
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, hS⟩, hL⟩, hcnt⟩
  · by_cases hjc : j = c
    · rw [hc hjc]; simp
    · have : Nat.beq j c = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hjc
      rw [this]; rfl
  · rintro ⟨i, q⟩ hm
    obtain ⟨hi, rfl⟩ := mem_accOf.1 hm
    obtain ⟨h1, h2⟩ := hrc i hi
    dsimp only
    exact ⟨neq_true h1, neq_true h2⟩

lemma searchY_true {n h c j : ℕ} {rest : Acc → Bool} {acc : Acc} {x y : ℕ} (hy : y < h)
    (hc : chk n c j acc (x, y) = true) (hr : rest ((j, (x, y)) :: acc) = true) :
    searchY n h c j rest acc x = true := by
  simp only [searchY, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨y, hy, hc, hr⟩

theorem search_complete (n w h c : ℕ) (P : ℕ → ℕ × ℕ)
    (hP : ∀ j, j < n → (P j).1 < w ∧ (P j).2 < h ∧ chk n c j (accOf P j) (P j) = true) :
    ∀ m j, j + m = n → search n w h c m j (accOf P j) = true := by
  intro m
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    intro j hj
    obtain ⟨hx, hy, hc⟩ := hP j (by omega)
    have hr := ih (j + 1) (by omega)
    simp only [search, List.any_eq_true, List.mem_range]
    exact ⟨(P j).1, hx, searchY_true hy hc hr⟩

/-! ### From a drawing to a successful search -/

lemma inB_of_strictIn {a b c q : ℕ × ℕ}
    (h : StrictIn (pt a.1 a.2) (pt b.1 b.2) (pt c.1 c.2) (pt q.1 q.2)) : inB a b c q = true := by
  unfold inB oriP
  rw [oriN_eq, oriN_eq, oriN_eq]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e : ∀ z : ℤ, 0 < z → sgI z = 2 := fun z hz => by
      unfold sgI; split_ifs <;> omega
    rw [e _ h1, e _ h2, e _ h3]; rfl
  · have e : ∀ z : ℤ, z < 0 → sgI z = 0 := fun z hz => by simp [sgI, hz]
    rw [e _ h1, e _ h2, e _ h3]; rfl

/-- In a nested sequence, every later point lies strictly inside the triangle of
`p_m, p_{m+1}, p_{m+2}`. -/
lemma nested_chain {n : ℕ} {p : ℕ → Pt} (hN : Nested n p) :
    ∀ i m, m + 3 + i < n → StrictIn (p m) (p (m + 1)) (p (m + 2)) (p (m + 3 + i)) := by
  obtain ⟨-, -, -, hst⟩ := hN
  have hin : ∀ m, m + 3 < n →
      toR (p (m + 3)) ∈ OT (toR (p m)) (toR (p (m + 1))) (toR (p (m + 2))) := by
    intro m hm
    have := hst (m + 3) (by omega) hm
    simp only [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 1 = m + 2 by omega] at this
    exact (strictIn_iff _ _ _ _).1 this
  intro i
  induction i with
  | zero => intro m hm; exact (strictIn_iff _ _ _ _).2 (hin m hm)
  | succ i ih =>
    intro m hm
    have h1 := (strictIn_iff _ _ _ _).1 (ih (m + 1) (by omega))
    have hsub := OT_sub (hin m (by omega))
    rw [← OT_rot] at hsub
    rw [strictIn_iff, show m + 3 + (i + 1) = m + 1 + 3 + i by omega]
    exact hsub h1

lemma count_ok (n j : ℕ) (P : ℕ → ℕ × ℕ) (hj2 : 2 ≤ j)
    (hx : ∀ s t, s < n → t < n → s ≠ t → (P s).1 ≠ (P t).1)
    (hy : ∀ s t, s < n → t < n → s ≠ t → (P s).2 ≠ (P t).2)
    (hin : ∀ k, j < k → k < n → StrictIn (pt (P (j - 2)).1 (P (j - 2)).2)
      (pt (P (j - 1)).1 (P (j - 1)).2) (pt (P j).1 (P j).2) (pt (P k).1 (P k).2)) :
    countOK n j (accOf P j) (P j) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hin
  show (Nat.ble _ _ && Nat.ble _ _) = true
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  have hbox : ∀ m, k + 2 < m → m < n →
      min (min (P k).1 (P (k + 1)).1) (P (k + 2)).1 ≤ (P m).1 ∧
      (P m).1 ≤ max (max (P k).1 (P (k + 1)).1) (P (k + 2)).1 ∧
      min (min (P k).2 (P (k + 1)).2) (P (k + 2)).2 ≤ (P m).2 ∧
      (P m).2 ≤ max (max (P k).2 (P (k + 1)).2) (P (k + 2)).2 := by
    intro m h1 h2
    have := strictIn_box (hin m h1 h2)
    simp only [pt] at this
    omega
  have hcard : ((Finset.Ioo (k + 2) n).card) = n - (k + 2) - 1 := by
    rw [Nat.card_Ioo]
  constructor
  · rw [← hcard, ← Finset.card_image_of_injOn (f := fun m => (P m).1)]
    · apply le_freeCount
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [Finset.mem_Ioo] at hm
      obtain ⟨b1, b2, -, -⟩ := hbox m hm.1 hm.2
      refine ⟨b1, b2, ?_⟩
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with e | e
      · exact hx m (k + 2) hm.2 (by omega) (by omega) e
      · rw [List.mem_map] at e
        obtain ⟨⟨t, qt⟩, ht, e⟩ := e
        obtain ⟨ht, rfl⟩ := mem_accOf.1 ht
        exact hx t m (by omega) hm.2 (by omega) e
    · intro a ha b hb e
      rw [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
      by_contra hne
      exact hx a b ha.2 hb.2 hne e
  · rw [← hcard, ← Finset.card_image_of_injOn (f := fun m => (P m).2)]
    · apply le_freeCount
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [Finset.mem_Ioo] at hm
      obtain ⟨-, -, b1, b2⟩ := hbox m hm.1 hm.2
      refine ⟨b1, b2, ?_⟩
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with e | e
      · exact hy m (k + 2) hm.2 (by omega) (by omega) e
      · rw [List.mem_map] at e
        obtain ⟨⟨t, qt⟩, ht, e⟩ := e
        obtain ⟨ht, rfl⟩ := mem_accOf.1 ht
        exact hy t m (by omega) hm.2 (by omega) e
    · intro a ha b hb e
      rw [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
      by_contra hne
      exact hy a b ha.2 hb.2 hne e

/-- If `P_n^3` (`n ≥ 3`) has a drawing with outer face `012` on the `w × h` grid, then for some
`c < 3` the search with vertex `c` at `(0,0)` succeeds. -/
theorem search_of_drawing {n w h : ℕ} (hn : 3 ≤ n) {pos : Fin n → Pt}
    (hD : DrawingOuter012 n w h pos) : ∃ c, c < 3 ∧ search n w h c n 0 [] = true := by
  obtain ⟨p', c, hc3, hDp, hpc⟩ := normalize hn hD
  have hN := lemma5_drawing_nested hn hDp
  set p : ℕ → Pt := fun j => if hj : j < n then p' ⟨j, hj⟩ else (0, 0) with hpdef
  have hp : ∀ j (hj : j < n), p j = p' ⟨j, hj⟩ := fun j hj => by
    simp only [hpdef, hj, ↓reduceDIte]
  have hp0 : ∀ j, ¬ j < n → p j = (0, 0) := fun j hj => by
    simp only [hpdef, hj, ↓reduceDIte]
  have g1 := hDp.1.1
  have hnn : ∀ j, 0 ≤ (p j).1 ∧ 0 ≤ (p j).2 := by
    intro j
    by_cases hj : j < n
    · rw [hp j hj]; exact ⟨(g1 _).1, (g1 _).2.2.1⟩
    · rw [hp0 j hj]; exact ⟨le_refl _, le_refl _⟩
  let P : ℕ → ℕ × ℕ := fun j => ((p j).1.toNat, (p j).2.toNat)
  have hz : ∀ j, ((P j).1 : ℤ) = (p j).1 ∧ ((P j).2 : ℤ) = (p j).2 := fun j =>
    ⟨Int.toNat_of_nonneg (hnn j).1, Int.toNat_of_nonneg (hnn j).2⟩
  have hPp : ∀ j, pt (P j).1 (P j).2 = p j := fun j => Prod.ext (hz j).1 (hz j).2
  obtain ⟨hx, hy, hnd, hst⟩ := hN
  have hxN : ∀ s t, s < n → t < n → s ≠ t → (P s).1 ≠ (P t).1 := by
    intro s t hs ht hst' e
    have := hx s t hs ht hst'
    have := hz s; have := hz t
    omega
  have hyN : ∀ s t, s < n → t < n → s ≠ t → (P s).2 ≠ (P t).2 := by
    intro s t hs ht hst' e
    have := hy s t hs ht hst'
    have := hz s; have := hz t
    omega
  refine ⟨c.val, hc3, ?_⟩
  refine search_complete n w h c.val P ?_ n 0 (by omega)
  intro j hj
  have zj := hz j
  have gj := g1 ⟨j, hj⟩
  rw [← hp j hj] at gj
  refine ⟨by omega, by omega, ?_⟩
  apply chk_complete
  · intro t ht
    exact ⟨hxN t j (by omega) hj (by omega), hyN t j (by omega) hj (by omega)⟩
  · intro hjc
    subst hjc
    have e : p c.val = (0, 0) := by rw [hp _ hj, Fin.eta, hpc]
    simp only [P, e]; rfl
  · intro _
    obtain ⟨s1, s2⟩ := span hn hDp
    have z0 := hz 0; have z1 := hz 1; have z2 := hz 2
    rw [hp 0 (by omega)] at z0; rw [hp 1 (by omega)] at z1; rw [hp 2 (by omega)] at z2
    simp only [c0, c1, c2] at s1 s2
    constructor <;> omega
  · intro k hk
    apply inB_of_strictIn
    rw [hPp, hPp, hPp, hPp]
    have := hst (k + 3) (by omega) (by omega)
    simpa only [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 1 = k + 2 by omega] using this
  · by_cases hj2 : 2 ≤ j
    · apply count_ok n j P hj2 hxN hyN
      intro k hjk hkn
      rw [hPp, hPp, hPp, hPp]
      have := nested_chain ⟨hx, hy, hnd, hst⟩ (k - j - 1) (j - 2) (by omega)
      simpa only [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega,
        show j - 2 + 3 + (k - j - 1) = k by omega] using this
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> rfl

/-! ### Collecting kernel evaluations -/

lemma any_range_false {f : ℕ → Bool} {m : ℕ} (h : ∀ i, i < m → f i = false) :
    (List.range m).any f = false := by
  rw [← Bool.not_eq_true, List.any_eq_true]
  rintro ⟨i, hi, hf⟩
  rw [h i (List.mem_range.1 hi)] at hf
  exact Bool.false_ne_true hf

lemma and_false_of {a b : Bool} (h : b = false) : (a && b) = false := by rw [h, Bool.and_false]

lemma searchY_false {n h c j : ℕ} {rest : Acc → Bool} {acc : Acc} {x : ℕ}
    (H : ∀ y, y < h → (chk n c j acc (x, y) && rest ((j, (x, y)) :: acc)) = false) :
    searchY n h c j rest acc x = false := any_range_false H

lemma search_false {n w h c m j : ℕ} {acc : Acc}
    (H : ∀ x, x < w → searchY n h c j (search n w h c m (j + 1)) acc x = false) :
    search n w h c (m + 1) j acc = false := any_range_false H

/-! ## Part 6. The kernel computations

`k6_*`: `6 × 6`, `k7_*`: `7 × 7`, `k8_*`: `8 × 8`, `k9_*`: `9 × 10`. Each theorem is evaluated by
the Lean kernel (`decide +kernel`) or combines such theorems; `kN_cC` is the whole search with
corner `C` at `(0,0)`. -/

set_option maxRecDepth 100000 in
theorem k6_1 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_2 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_3 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_4 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_5 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_6 : searchY 6 6 0 0 (search 6 6 6 0 5 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_c0 : search 6 6 6 0 6 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k6_1
    | 1, _ => k6_2
    | 2, _ => k6_3
    | 3, _ => k6_4
    | 4, _ => k6_5
    | 5, _ => k6_6
    | _ + 6, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k6_7 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_8 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_9 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_10 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_11 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_12 : searchY 6 6 1 0 (search 6 6 6 1 5 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_c1 : search 6 6 6 1 6 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k6_7
    | 1, _ => k6_8
    | 2, _ => k6_9
    | 3, _ => k6_10
    | 4, _ => k6_11
    | 5, _ => k6_12
    | _ + 6, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k6_13 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_14 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_15 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_16 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_17 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_18 : searchY 6 6 2 0 (search 6 6 6 2 5 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k6_c2 : search 6 6 6 2 6 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k6_13
    | 1, _ => k6_14
    | 2, _ => k6_15
    | 3, _ => k6_16
    | 4, _ => k6_17
    | 5, _ => k6_18
    | _ + 6, hx => absurd hx (by omega)


set_option maxRecDepth 100000 in
theorem k7_1 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_2 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_3 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_4 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_5 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_6 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_7 : searchY 7 7 0 0 (search 7 7 7 0 6 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_c0 : search 7 7 7 0 7 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k7_1
    | 1, _ => k7_2
    | 2, _ => k7_3
    | 3, _ => k7_4
    | 4, _ => k7_5
    | 5, _ => k7_6
    | 6, _ => k7_7
    | _ + 7, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k7_8 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_9 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_10 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_11 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_12 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_13 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_14 : searchY 7 7 1 0 (search 7 7 7 1 6 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_c1 : search 7 7 7 1 7 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k7_8
    | 1, _ => k7_9
    | 2, _ => k7_10
    | 3, _ => k7_11
    | 4, _ => k7_12
    | 5, _ => k7_13
    | 6, _ => k7_14
    | _ + 7, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k7_15 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_16 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_17 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_18 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_19 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_20 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_21 : searchY 7 7 2 0 (search 7 7 7 2 6 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k7_c2 : search 7 7 7 2 7 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k7_15
    | 1, _ => k7_16
    | 2, _ => k7_17
    | 3, _ => k7_18
    | 4, _ => k7_19
    | 5, _ => k7_20
    | 6, _ => k7_21
    | _ + 7, hx => absurd hx (by omega)


set_option maxRecDepth 100000 in
theorem k8_3 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_4 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_5 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_6 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_7 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_8 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_9 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_10 : searchY 8 8 0 1 (search 8 8 8 0 6 2) [(0, (0, 0))] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_2 : (chk 8 0 0 [] (0, 0) && search 8 8 8 0 7 1 [(0, (0, 0))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => k8_3
    | 1, _ => k8_4
    | 2, _ => k8_5
    | 3, _ => k8_6
    | 4, _ => k8_7
    | 5, _ => k8_8
    | 6, _ => k8_9
    | 7, _ => k8_10
    | _ + 8, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k8_1 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 0 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_2
    | 1, _ => (by decide +kernel : (chk 8 0 0 [] (0, 1) && search 8 8 8 0 7 1 [(0, (0, 1))]) = false)
    | 2, _ => (by decide +kernel : (chk 8 0 0 [] (0, 2) && search 8 8 8 0 7 1 [(0, (0, 2))]) = false)
    | 3, _ => (by decide +kernel : (chk 8 0 0 [] (0, 3) && search 8 8 8 0 7 1 [(0, (0, 3))]) = false)
    | 4, _ => (by decide +kernel : (chk 8 0 0 [] (0, 4) && search 8 8 8 0 7 1 [(0, (0, 4))]) = false)
    | 5, _ => (by decide +kernel : (chk 8 0 0 [] (0, 5) && search 8 8 8 0 7 1 [(0, (0, 5))]) = false)
    | 6, _ => (by decide +kernel : (chk 8 0 0 [] (0, 6) && search 8 8 8 0 7 1 [(0, (0, 6))]) = false)
    | 7, _ => (by decide +kernel : (chk 8 0 0 [] (0, 7) && search 8 8 8 0 7 1 [(0, (0, 7))]) = false)
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_11 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_12 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_13 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_14 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_15 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_16 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_17 : searchY 8 8 0 0 (search 8 8 8 0 7 1) [] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_c0 : search 8 8 8 0 8 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k8_1
    | 1, _ => k8_11
    | 2, _ => k8_12
    | 3, _ => k8_13
    | 4, _ => k8_14
    | 5, _ => k8_15
    | 6, _ => k8_16
    | 7, _ => k8_17
    | _ + 8, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k8_18 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_19 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_20 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_21 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_22 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_23 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_24 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_25 : searchY 8 8 1 0 (search 8 8 8 1 7 1) [] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_c1 : search 8 8 8 1 8 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k8_18
    | 1, _ => k8_19
    | 2, _ => k8_20
    | 3, _ => k8_21
    | 4, _ => k8_22
    | 5, _ => k8_23
    | 6, _ => k8_24
    | 7, _ => k8_25
    | _ + 8, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k8_27 : (chk 8 2 0 [] (0, 0) && search 8 8 8 2 7 1 [(0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_28 : (chk 8 2 0 [] (0, 1) && search 8 8 8 2 7 1 [(0, (0, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_29 : (chk 8 2 0 [] (0, 2) && search 8 8 8 2 7 1 [(0, (0, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_30 : (chk 8 2 0 [] (0, 3) && search 8 8 8 2 7 1 [(0, (0, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_31 : (chk 8 2 0 [] (0, 4) && search 8 8 8 2 7 1 [(0, (0, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_32 : (chk 8 2 0 [] (0, 5) && search 8 8 8 2 7 1 [(0, (0, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_33 : (chk 8 2 0 [] (0, 6) && search 8 8 8 2 7 1 [(0, (0, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_34 : (chk 8 2 0 [] (0, 7) && search 8 8 8 2 7 1 [(0, (0, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_26 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 0 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_27
    | 1, _ => k8_28
    | 2, _ => k8_29
    | 3, _ => k8_30
    | 4, _ => k8_31
    | 5, _ => k8_32
    | 6, _ => k8_33
    | 7, _ => k8_34
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_36 : (chk 8 2 0 [] (1, 0) && search 8 8 8 2 7 1 [(0, (1, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_37 : (chk 8 2 0 [] (1, 1) && search 8 8 8 2 7 1 [(0, (1, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_38 : (chk 8 2 0 [] (1, 2) && search 8 8 8 2 7 1 [(0, (1, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_39 : (chk 8 2 0 [] (1, 3) && search 8 8 8 2 7 1 [(0, (1, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_40 : (chk 8 2 0 [] (1, 4) && search 8 8 8 2 7 1 [(0, (1, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_41 : (chk 8 2 0 [] (1, 5) && search 8 8 8 2 7 1 [(0, (1, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_42 : (chk 8 2 0 [] (1, 6) && search 8 8 8 2 7 1 [(0, (1, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_43 : (chk 8 2 0 [] (1, 7) && search 8 8 8 2 7 1 [(0, (1, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_35 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 1 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_36
    | 1, _ => k8_37
    | 2, _ => k8_38
    | 3, _ => k8_39
    | 4, _ => k8_40
    | 5, _ => k8_41
    | 6, _ => k8_42
    | 7, _ => k8_43
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_45 : (chk 8 2 0 [] (2, 0) && search 8 8 8 2 7 1 [(0, (2, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_46 : (chk 8 2 0 [] (2, 1) && search 8 8 8 2 7 1 [(0, (2, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_47 : (chk 8 2 0 [] (2, 2) && search 8 8 8 2 7 1 [(0, (2, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_48 : (chk 8 2 0 [] (2, 3) && search 8 8 8 2 7 1 [(0, (2, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_49 : (chk 8 2 0 [] (2, 4) && search 8 8 8 2 7 1 [(0, (2, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_50 : (chk 8 2 0 [] (2, 5) && search 8 8 8 2 7 1 [(0, (2, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_51 : (chk 8 2 0 [] (2, 6) && search 8 8 8 2 7 1 [(0, (2, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_52 : (chk 8 2 0 [] (2, 7) && search 8 8 8 2 7 1 [(0, (2, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_44 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 2 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_45
    | 1, _ => k8_46
    | 2, _ => k8_47
    | 3, _ => k8_48
    | 4, _ => k8_49
    | 5, _ => k8_50
    | 6, _ => k8_51
    | 7, _ => k8_52
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_54 : (chk 8 2 0 [] (3, 0) && search 8 8 8 2 7 1 [(0, (3, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_55 : (chk 8 2 0 [] (3, 1) && search 8 8 8 2 7 1 [(0, (3, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_56 : (chk 8 2 0 [] (3, 2) && search 8 8 8 2 7 1 [(0, (3, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_57 : (chk 8 2 0 [] (3, 3) && search 8 8 8 2 7 1 [(0, (3, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_58 : (chk 8 2 0 [] (3, 4) && search 8 8 8 2 7 1 [(0, (3, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_59 : (chk 8 2 0 [] (3, 5) && search 8 8 8 2 7 1 [(0, (3, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_60 : (chk 8 2 0 [] (3, 6) && search 8 8 8 2 7 1 [(0, (3, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_61 : (chk 8 2 0 [] (3, 7) && search 8 8 8 2 7 1 [(0, (3, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_53 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 3 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_54
    | 1, _ => k8_55
    | 2, _ => k8_56
    | 3, _ => k8_57
    | 4, _ => k8_58
    | 5, _ => k8_59
    | 6, _ => k8_60
    | 7, _ => k8_61
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_63 : (chk 8 2 0 [] (4, 0) && search 8 8 8 2 7 1 [(0, (4, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_64 : (chk 8 2 0 [] (4, 1) && search 8 8 8 2 7 1 [(0, (4, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_65 : (chk 8 2 0 [] (4, 2) && search 8 8 8 2 7 1 [(0, (4, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_66 : (chk 8 2 0 [] (4, 3) && search 8 8 8 2 7 1 [(0, (4, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_67 : (chk 8 2 0 [] (4, 4) && search 8 8 8 2 7 1 [(0, (4, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_68 : (chk 8 2 0 [] (4, 5) && search 8 8 8 2 7 1 [(0, (4, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_69 : (chk 8 2 0 [] (4, 6) && search 8 8 8 2 7 1 [(0, (4, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_70 : (chk 8 2 0 [] (4, 7) && search 8 8 8 2 7 1 [(0, (4, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_62 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 4 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_63
    | 1, _ => k8_64
    | 2, _ => k8_65
    | 3, _ => k8_66
    | 4, _ => k8_67
    | 5, _ => k8_68
    | 6, _ => k8_69
    | 7, _ => k8_70
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_72 : (chk 8 2 0 [] (5, 0) && search 8 8 8 2 7 1 [(0, (5, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_73 : (chk 8 2 0 [] (5, 1) && search 8 8 8 2 7 1 [(0, (5, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_74 : (chk 8 2 0 [] (5, 2) && search 8 8 8 2 7 1 [(0, (5, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_75 : (chk 8 2 0 [] (5, 3) && search 8 8 8 2 7 1 [(0, (5, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_76 : (chk 8 2 0 [] (5, 4) && search 8 8 8 2 7 1 [(0, (5, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_77 : (chk 8 2 0 [] (5, 5) && search 8 8 8 2 7 1 [(0, (5, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_78 : (chk 8 2 0 [] (5, 6) && search 8 8 8 2 7 1 [(0, (5, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_79 : (chk 8 2 0 [] (5, 7) && search 8 8 8 2 7 1 [(0, (5, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_71 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 5 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_72
    | 1, _ => k8_73
    | 2, _ => k8_74
    | 3, _ => k8_75
    | 4, _ => k8_76
    | 5, _ => k8_77
    | 6, _ => k8_78
    | 7, _ => k8_79
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_81 : (chk 8 2 0 [] (6, 0) && search 8 8 8 2 7 1 [(0, (6, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_82 : (chk 8 2 0 [] (6, 1) && search 8 8 8 2 7 1 [(0, (6, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_83 : (chk 8 2 0 [] (6, 2) && search 8 8 8 2 7 1 [(0, (6, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_84 : (chk 8 2 0 [] (6, 3) && search 8 8 8 2 7 1 [(0, (6, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_85 : (chk 8 2 0 [] (6, 4) && search 8 8 8 2 7 1 [(0, (6, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_86 : (chk 8 2 0 [] (6, 5) && search 8 8 8 2 7 1 [(0, (6, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_87 : (chk 8 2 0 [] (6, 6) && search 8 8 8 2 7 1 [(0, (6, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_88 : (chk 8 2 0 [] (6, 7) && search 8 8 8 2 7 1 [(0, (6, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_80 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 6 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_81
    | 1, _ => k8_82
    | 2, _ => k8_83
    | 3, _ => k8_84
    | 4, _ => k8_85
    | 5, _ => k8_86
    | 6, _ => k8_87
    | 7, _ => k8_88
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_90 : (chk 8 2 0 [] (7, 0) && search 8 8 8 2 7 1 [(0, (7, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_91 : (chk 8 2 0 [] (7, 1) && search 8 8 8 2 7 1 [(0, (7, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_92 : (chk 8 2 0 [] (7, 2) && search 8 8 8 2 7 1 [(0, (7, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_93 : (chk 8 2 0 [] (7, 3) && search 8 8 8 2 7 1 [(0, (7, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_94 : (chk 8 2 0 [] (7, 4) && search 8 8 8 2 7 1 [(0, (7, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_95 : (chk 8 2 0 [] (7, 5) && search 8 8 8 2 7 1 [(0, (7, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_96 : (chk 8 2 0 [] (7, 6) && search 8 8 8 2 7 1 [(0, (7, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_97 : (chk 8 2 0 [] (7, 7) && search 8 8 8 2 7 1 [(0, (7, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k8_89 : searchY 8 8 2 0 (search 8 8 8 2 7 1) [] 7 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k8_90
    | 1, _ => k8_91
    | 2, _ => k8_92
    | 3, _ => k8_93
    | 4, _ => k8_94
    | 5, _ => k8_95
    | 6, _ => k8_96
    | 7, _ => k8_97
    | _ + 8, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k8_c2 : search 8 8 8 2 8 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k8_26
    | 1, _ => k8_35
    | 2, _ => k8_44
    | 3, _ => k8_53
    | 4, _ => k8_62
    | 5, _ => k8_71
    | 6, _ => k8_80
    | 7, _ => k8_89
    | _ + 8, hx => absurd hx (by omega)


set_option maxRecDepth 100000 in
theorem k9_3 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_4 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_5 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_6 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_7 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_8 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_9 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_10 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_12 : (chk 9 0 1 [(0, (0, 0))] (8, 1) && search 9 9 10 0 7 2 [(1, (8, 1)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_13 : (chk 9 0 1 [(0, (0, 0))] (8, 2) && search 9 9 10 0 7 2 [(1, (8, 2)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_14 : (chk 9 0 1 [(0, (0, 0))] (8, 3) && search 9 9 10 0 7 2 [(1, (8, 3)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_15 : (chk 9 0 1 [(0, (0, 0))] (8, 4) && search 9 9 10 0 7 2 [(1, (8, 4)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_16 : (chk 9 0 1 [(0, (0, 0))] (8, 5) && search 9 9 10 0 7 2 [(1, (8, 5)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_17 : (chk 9 0 1 [(0, (0, 0))] (8, 6) && search 9 9 10 0 7 2 [(1, (8, 6)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_18 : (chk 9 0 1 [(0, (0, 0))] (8, 7) && search 9 9 10 0 7 2 [(1, (8, 7)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_19 : (chk 9 0 1 [(0, (0, 0))] (8, 8) && search 9 9 10 0 7 2 [(1, (8, 8)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_20 : (chk 9 0 1 [(0, (0, 0))] (8, 9) && search 9 9 10 0 7 2 [(1, (8, 9)), (0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_11 : searchY 9 10 0 1 (search 9 9 10 0 7 2) [(0, (0, 0))] 8 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => (by decide +kernel : (chk 9 0 1 [(0, (0, 0))] (8, 0) && search 9 9 10 0 7 2 [(1, (8, 0)), (0, (0, 0))]) = false)
    | 1, _ => k9_12
    | 2, _ => k9_13
    | 3, _ => k9_14
    | 4, _ => k9_15
    | 5, _ => k9_16
    | 6, _ => k9_17
    | 7, _ => k9_18
    | 8, _ => k9_19
    | 9, _ => k9_20
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_2 : (chk 9 0 0 [] (0, 0) && search 9 9 10 0 8 1 [(0, (0, 0))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => k9_3
    | 1, _ => k9_4
    | 2, _ => k9_5
    | 3, _ => k9_6
    | 4, _ => k9_7
    | 5, _ => k9_8
    | 6, _ => k9_9
    | 7, _ => k9_10
    | 8, _ => k9_11
    | _ + 9, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k9_1 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 0 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_2
    | 1, _ => (by decide +kernel : (chk 9 0 0 [] (0, 1) && search 9 9 10 0 8 1 [(0, (0, 1))]) = false)
    | 2, _ => (by decide +kernel : (chk 9 0 0 [] (0, 2) && search 9 9 10 0 8 1 [(0, (0, 2))]) = false)
    | 3, _ => (by decide +kernel : (chk 9 0 0 [] (0, 3) && search 9 9 10 0 8 1 [(0, (0, 3))]) = false)
    | 4, _ => (by decide +kernel : (chk 9 0 0 [] (0, 4) && search 9 9 10 0 8 1 [(0, (0, 4))]) = false)
    | 5, _ => (by decide +kernel : (chk 9 0 0 [] (0, 5) && search 9 9 10 0 8 1 [(0, (0, 5))]) = false)
    | 6, _ => (by decide +kernel : (chk 9 0 0 [] (0, 6) && search 9 9 10 0 8 1 [(0, (0, 6))]) = false)
    | 7, _ => (by decide +kernel : (chk 9 0 0 [] (0, 7) && search 9 9 10 0 8 1 [(0, (0, 7))]) = false)
    | 8, _ => (by decide +kernel : (chk 9 0 0 [] (0, 8) && search 9 9 10 0 8 1 [(0, (0, 8))]) = false)
    | 9, _ => (by decide +kernel : (chk 9 0 0 [] (0, 9) && search 9 9 10 0 8 1 [(0, (0, 9))]) = false)
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_21 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_22 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_23 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_24 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_25 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_26 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_27 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_28 : searchY 9 10 0 0 (search 9 9 10 0 8 1) [] 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_c0 : search 9 9 10 0 9 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k9_1
    | 1, _ => k9_21
    | 2, _ => k9_22
    | 3, _ => k9_23
    | 4, _ => k9_24
    | 5, _ => k9_25
    | 6, _ => k9_26
    | 7, _ => k9_27
    | 8, _ => k9_28
    | _ + 9, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k9_29 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_31 : (chk 9 1 0 [] (1, 4) && search 9 9 10 1 8 1 [(0, (1, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_32 : (chk 9 1 0 [] (1, 5) && search 9 9 10 1 8 1 [(0, (1, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_33 : (chk 9 1 0 [] (1, 6) && search 9 9 10 1 8 1 [(0, (1, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_34 : (chk 9 1 0 [] (1, 7) && search 9 9 10 1 8 1 [(0, (1, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_35 : (chk 9 1 0 [] (1, 8) && search 9 9 10 1 8 1 [(0, (1, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_36 : (chk 9 1 0 [] (1, 9) && search 9 9 10 1 8 1 [(0, (1, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_30 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 1 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => (by decide +kernel : (chk 9 1 0 [] (1, 0) && search 9 9 10 1 8 1 [(0, (1, 0))]) = false)
    | 1, _ => (by decide +kernel : (chk 9 1 0 [] (1, 1) && search 9 9 10 1 8 1 [(0, (1, 1))]) = false)
    | 2, _ => (by decide +kernel : (chk 9 1 0 [] (1, 2) && search 9 9 10 1 8 1 [(0, (1, 2))]) = false)
    | 3, _ => (by decide +kernel : (chk 9 1 0 [] (1, 3) && search 9 9 10 1 8 1 [(0, (1, 3))]) = false)
    | 4, _ => k9_31
    | 5, _ => k9_32
    | 6, _ => k9_33
    | 7, _ => k9_34
    | 8, _ => k9_35
    | 9, _ => k9_36
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_37 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_38 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_39 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_40 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_41 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_42 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_44 : (chk 9 1 0 [] (8, 1) && search 9 9 10 1 8 1 [(0, (8, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_45 : (chk 9 1 0 [] (8, 2) && search 9 9 10 1 8 1 [(0, (8, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_46 : (chk 9 1 0 [] (8, 3) && search 9 9 10 1 8 1 [(0, (8, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_47 : (chk 9 1 0 [] (8, 4) && search 9 9 10 1 8 1 [(0, (8, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_48 : (chk 9 1 0 [] (8, 5) && search 9 9 10 1 8 1 [(0, (8, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_49 : (chk 9 1 0 [] (8, 6) && search 9 9 10 1 8 1 [(0, (8, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_50 : (chk 9 1 0 [] (8, 7) && search 9 9 10 1 8 1 [(0, (8, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_51 : (chk 9 1 0 [] (8, 8) && search 9 9 10 1 8 1 [(0, (8, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_52 : (chk 9 1 0 [] (8, 9) && search 9 9 10 1 8 1 [(0, (8, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_43 : searchY 9 10 1 0 (search 9 9 10 1 8 1) [] 8 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => (by decide +kernel : (chk 9 1 0 [] (8, 0) && search 9 9 10 1 8 1 [(0, (8, 0))]) = false)
    | 1, _ => k9_44
    | 2, _ => k9_45
    | 3, _ => k9_46
    | 4, _ => k9_47
    | 5, _ => k9_48
    | 6, _ => k9_49
    | 7, _ => k9_50
    | 8, _ => k9_51
    | 9, _ => k9_52
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_c1 : search 9 9 10 1 9 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k9_29
    | 1, _ => k9_30
    | 2, _ => k9_37
    | 3, _ => k9_38
    | 4, _ => k9_39
    | 5, _ => k9_40
    | 6, _ => k9_41
    | 7, _ => k9_42
    | 8, _ => k9_43
    | _ + 9, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k9_54 : (chk 9 2 0 [] (0, 0) && search 9 9 10 2 8 1 [(0, (0, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_55 : (chk 9 2 0 [] (0, 1) && search 9 9 10 2 8 1 [(0, (0, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_56 : (chk 9 2 0 [] (0, 2) && search 9 9 10 2 8 1 [(0, (0, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_57 : (chk 9 2 0 [] (0, 3) && search 9 9 10 2 8 1 [(0, (0, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_58 : (chk 9 2 0 [] (0, 4) && search 9 9 10 2 8 1 [(0, (0, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_59 : (chk 9 2 0 [] (0, 5) && search 9 9 10 2 8 1 [(0, (0, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_60 : (chk 9 2 0 [] (0, 6) && search 9 9 10 2 8 1 [(0, (0, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_61 : (chk 9 2 0 [] (0, 7) && search 9 9 10 2 8 1 [(0, (0, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_62 : (chk 9 2 0 [] (0, 8) && search 9 9 10 2 8 1 [(0, (0, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_63 : (chk 9 2 0 [] (0, 9) && search 9 9 10 2 8 1 [(0, (0, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_53 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 0 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_54
    | 1, _ => k9_55
    | 2, _ => k9_56
    | 3, _ => k9_57
    | 4, _ => k9_58
    | 5, _ => k9_59
    | 6, _ => k9_60
    | 7, _ => k9_61
    | 8, _ => k9_62
    | 9, _ => k9_63
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_65 : (chk 9 2 0 [] (1, 0) && search 9 9 10 2 8 1 [(0, (1, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_66 : (chk 9 2 0 [] (1, 1) && search 9 9 10 2 8 1 [(0, (1, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_67 : (chk 9 2 0 [] (1, 2) && search 9 9 10 2 8 1 [(0, (1, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_68 : (chk 9 2 0 [] (1, 3) && search 9 9 10 2 8 1 [(0, (1, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_69 : (chk 9 2 0 [] (1, 4) && search 9 9 10 2 8 1 [(0, (1, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_70 : (chk 9 2 0 [] (1, 5) && search 9 9 10 2 8 1 [(0, (1, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_71 : (chk 9 2 0 [] (1, 6) && search 9 9 10 2 8 1 [(0, (1, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_72 : (chk 9 2 0 [] (1, 7) && search 9 9 10 2 8 1 [(0, (1, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_73 : (chk 9 2 0 [] (1, 8) && search 9 9 10 2 8 1 [(0, (1, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_74 : (chk 9 2 0 [] (1, 9) && search 9 9 10 2 8 1 [(0, (1, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_64 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 1 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_65
    | 1, _ => k9_66
    | 2, _ => k9_67
    | 3, _ => k9_68
    | 4, _ => k9_69
    | 5, _ => k9_70
    | 6, _ => k9_71
    | 7, _ => k9_72
    | 8, _ => k9_73
    | 9, _ => k9_74
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_76 : (chk 9 2 0 [] (2, 0) && search 9 9 10 2 8 1 [(0, (2, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_77 : (chk 9 2 0 [] (2, 1) && search 9 9 10 2 8 1 [(0, (2, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_78 : (chk 9 2 0 [] (2, 2) && search 9 9 10 2 8 1 [(0, (2, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_79 : (chk 9 2 0 [] (2, 3) && search 9 9 10 2 8 1 [(0, (2, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_80 : (chk 9 2 0 [] (2, 4) && search 9 9 10 2 8 1 [(0, (2, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_81 : (chk 9 2 0 [] (2, 5) && search 9 9 10 2 8 1 [(0, (2, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_82 : (chk 9 2 0 [] (2, 6) && search 9 9 10 2 8 1 [(0, (2, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_83 : (chk 9 2 0 [] (2, 7) && search 9 9 10 2 8 1 [(0, (2, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_84 : (chk 9 2 0 [] (2, 8) && search 9 9 10 2 8 1 [(0, (2, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_85 : (chk 9 2 0 [] (2, 9) && search 9 9 10 2 8 1 [(0, (2, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_75 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 2 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_76
    | 1, _ => k9_77
    | 2, _ => k9_78
    | 3, _ => k9_79
    | 4, _ => k9_80
    | 5, _ => k9_81
    | 6, _ => k9_82
    | 7, _ => k9_83
    | 8, _ => k9_84
    | 9, _ => k9_85
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_87 : (chk 9 2 0 [] (3, 0) && search 9 9 10 2 8 1 [(0, (3, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_88 : (chk 9 2 0 [] (3, 1) && search 9 9 10 2 8 1 [(0, (3, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_89 : (chk 9 2 0 [] (3, 2) && search 9 9 10 2 8 1 [(0, (3, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_90 : (chk 9 2 0 [] (3, 3) && search 9 9 10 2 8 1 [(0, (3, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_91 : (chk 9 2 0 [] (3, 4) && search 9 9 10 2 8 1 [(0, (3, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_92 : (chk 9 2 0 [] (3, 5) && search 9 9 10 2 8 1 [(0, (3, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_93 : (chk 9 2 0 [] (3, 6) && search 9 9 10 2 8 1 [(0, (3, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_94 : (chk 9 2 0 [] (3, 7) && search 9 9 10 2 8 1 [(0, (3, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_95 : (chk 9 2 0 [] (3, 8) && search 9 9 10 2 8 1 [(0, (3, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_96 : (chk 9 2 0 [] (3, 9) && search 9 9 10 2 8 1 [(0, (3, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_86 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 3 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_87
    | 1, _ => k9_88
    | 2, _ => k9_89
    | 3, _ => k9_90
    | 4, _ => k9_91
    | 5, _ => k9_92
    | 6, _ => k9_93
    | 7, _ => k9_94
    | 8, _ => k9_95
    | 9, _ => k9_96
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_98 : (chk 9 2 0 [] (4, 0) && search 9 9 10 2 8 1 [(0, (4, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_99 : (chk 9 2 0 [] (4, 1) && search 9 9 10 2 8 1 [(0, (4, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_100 : (chk 9 2 0 [] (4, 2) && search 9 9 10 2 8 1 [(0, (4, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_101 : (chk 9 2 0 [] (4, 3) && search 9 9 10 2 8 1 [(0, (4, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_102 : (chk 9 2 0 [] (4, 4) && search 9 9 10 2 8 1 [(0, (4, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_103 : (chk 9 2 0 [] (4, 5) && search 9 9 10 2 8 1 [(0, (4, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_104 : (chk 9 2 0 [] (4, 6) && search 9 9 10 2 8 1 [(0, (4, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_105 : (chk 9 2 0 [] (4, 7) && search 9 9 10 2 8 1 [(0, (4, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_106 : (chk 9 2 0 [] (4, 8) && search 9 9 10 2 8 1 [(0, (4, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_107 : (chk 9 2 0 [] (4, 9) && search 9 9 10 2 8 1 [(0, (4, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_97 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 4 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_98
    | 1, _ => k9_99
    | 2, _ => k9_100
    | 3, _ => k9_101
    | 4, _ => k9_102
    | 5, _ => k9_103
    | 6, _ => k9_104
    | 7, _ => k9_105
    | 8, _ => k9_106
    | 9, _ => k9_107
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_109 : (chk 9 2 0 [] (5, 0) && search 9 9 10 2 8 1 [(0, (5, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_110 : (chk 9 2 0 [] (5, 1) && search 9 9 10 2 8 1 [(0, (5, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_111 : (chk 9 2 0 [] (5, 2) && search 9 9 10 2 8 1 [(0, (5, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_112 : (chk 9 2 0 [] (5, 3) && search 9 9 10 2 8 1 [(0, (5, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_113 : (chk 9 2 0 [] (5, 4) && search 9 9 10 2 8 1 [(0, (5, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_114 : (chk 9 2 0 [] (5, 5) && search 9 9 10 2 8 1 [(0, (5, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_115 : (chk 9 2 0 [] (5, 6) && search 9 9 10 2 8 1 [(0, (5, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_116 : (chk 9 2 0 [] (5, 7) && search 9 9 10 2 8 1 [(0, (5, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_117 : (chk 9 2 0 [] (5, 8) && search 9 9 10 2 8 1 [(0, (5, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_118 : (chk 9 2 0 [] (5, 9) && search 9 9 10 2 8 1 [(0, (5, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_108 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 5 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_109
    | 1, _ => k9_110
    | 2, _ => k9_111
    | 3, _ => k9_112
    | 4, _ => k9_113
    | 5, _ => k9_114
    | 6, _ => k9_115
    | 7, _ => k9_116
    | 8, _ => k9_117
    | 9, _ => k9_118
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_120 : (chk 9 2 0 [] (6, 0) && search 9 9 10 2 8 1 [(0, (6, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_121 : (chk 9 2 0 [] (6, 1) && search 9 9 10 2 8 1 [(0, (6, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_122 : (chk 9 2 0 [] (6, 2) && search 9 9 10 2 8 1 [(0, (6, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_123 : (chk 9 2 0 [] (6, 3) && search 9 9 10 2 8 1 [(0, (6, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_124 : (chk 9 2 0 [] (6, 4) && search 9 9 10 2 8 1 [(0, (6, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_125 : (chk 9 2 0 [] (6, 5) && search 9 9 10 2 8 1 [(0, (6, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_126 : (chk 9 2 0 [] (6, 6) && search 9 9 10 2 8 1 [(0, (6, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_127 : (chk 9 2 0 [] (6, 7) && search 9 9 10 2 8 1 [(0, (6, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_128 : (chk 9 2 0 [] (6, 8) && search 9 9 10 2 8 1 [(0, (6, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_129 : (chk 9 2 0 [] (6, 9) && search 9 9 10 2 8 1 [(0, (6, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_119 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 6 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_120
    | 1, _ => k9_121
    | 2, _ => k9_122
    | 3, _ => k9_123
    | 4, _ => k9_124
    | 5, _ => k9_125
    | 6, _ => k9_126
    | 7, _ => k9_127
    | 8, _ => k9_128
    | 9, _ => k9_129
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_131 : (chk 9 2 0 [] (7, 0) && search 9 9 10 2 8 1 [(0, (7, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_132 : (chk 9 2 0 [] (7, 1) && search 9 9 10 2 8 1 [(0, (7, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_133 : (chk 9 2 0 [] (7, 2) && search 9 9 10 2 8 1 [(0, (7, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_134 : (chk 9 2 0 [] (7, 3) && search 9 9 10 2 8 1 [(0, (7, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_135 : (chk 9 2 0 [] (7, 4) && search 9 9 10 2 8 1 [(0, (7, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_136 : (chk 9 2 0 [] (7, 5) && search 9 9 10 2 8 1 [(0, (7, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_137 : (chk 9 2 0 [] (7, 6) && search 9 9 10 2 8 1 [(0, (7, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_138 : (chk 9 2 0 [] (7, 7) && search 9 9 10 2 8 1 [(0, (7, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_139 : (chk 9 2 0 [] (7, 8) && search 9 9 10 2 8 1 [(0, (7, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_140 : (chk 9 2 0 [] (7, 9) && search 9 9 10 2 8 1 [(0, (7, 9))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_130 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 7 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_131
    | 1, _ => k9_132
    | 2, _ => k9_133
    | 3, _ => k9_134
    | 4, _ => k9_135
    | 5, _ => k9_136
    | 6, _ => k9_137
    | 7, _ => k9_138
    | 8, _ => k9_139
    | 9, _ => k9_140
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_142 : (chk 9 2 0 [] (8, 0) && search 9 9 10 2 8 1 [(0, (8, 0))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_143 : (chk 9 2 0 [] (8, 1) && search 9 9 10 2 8 1 [(0, (8, 1))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_144 : (chk 9 2 0 [] (8, 2) && search 9 9 10 2 8 1 [(0, (8, 2))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_145 : (chk 9 2 0 [] (8, 3) && search 9 9 10 2 8 1 [(0, (8, 3))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_146 : (chk 9 2 0 [] (8, 4) && search 9 9 10 2 8 1 [(0, (8, 4))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_147 : (chk 9 2 0 [] (8, 5) && search 9 9 10 2 8 1 [(0, (8, 5))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_148 : (chk 9 2 0 [] (8, 6) && search 9 9 10 2 8 1 [(0, (8, 6))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_149 : (chk 9 2 0 [] (8, 7) && search 9 9 10 2 8 1 [(0, (8, 7))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_150 : (chk 9 2 0 [] (8, 8) && search 9 9 10 2 8 1 [(0, (8, 8))]) = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_152 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_153 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_154 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_155 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_156 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_157 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_158 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_159 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_160 : searchY 9 10 2 1 (search 9 9 10 2 7 2) [(0, (8, 9))] 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem k9_151 : (chk 9 2 0 [] (8, 9) && search 9 9 10 2 8 1 [(0, (8, 9))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => k9_152
    | 1, _ => k9_153
    | 2, _ => k9_154
    | 3, _ => k9_155
    | 4, _ => k9_156
    | 5, _ => k9_157
    | 6, _ => k9_158
    | 7, _ => k9_159
    | 8, _ => k9_160
    | _ + 9, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem k9_141 : searchY 9 10 2 0 (search 9 9 10 2 8 1) [] 8 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => k9_142
    | 1, _ => k9_143
    | 2, _ => k9_144
    | 3, _ => k9_145
    | 4, _ => k9_146
    | 5, _ => k9_147
    | 6, _ => k9_148
    | 7, _ => k9_149
    | 8, _ => k9_150
    | 9, _ => k9_151
    | _ + 10, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem k9_c2 : search 9 9 10 2 9 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => k9_53
    | 1, _ => k9_64
    | 2, _ => k9_75
    | 3, _ => k9_86
    | 4, _ => k9_97
    | 5, _ => k9_108
    | 6, _ => k9_119
    | 7, _ => k9_130
    | 8, _ => k9_141
    | _ + 9, hx => absurd hx (by omega)



/-! ## Part 7. Main results on lower bounds -/

/-- `P_6^3` has no drawing with outer face `012` on the `6 × 6` grid. -/
theorem pn3_no_6x6 : ¬ ∃ pos : Fin 6 → Pt, DrawingOuter012 6 6 6 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨c, hc, hs⟩ := search_of_drawing (by norm_num) hD
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [k6_c0] at hs; exact Bool.false_ne_true hs
  · rw [k6_c1] at hs; exact Bool.false_ne_true hs
  · rw [k6_c2] at hs; exact Bool.false_ne_true hs

/-- `P_7^3` has no drawing with outer face `012` on the `7 × 7` grid. -/
theorem pn3_no_7x7 : ¬ ∃ pos : Fin 7 → Pt, DrawingOuter012 7 7 7 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨c, hc, hs⟩ := search_of_drawing (by norm_num) hD
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [k7_c0] at hs; exact Bool.false_ne_true hs
  · rw [k7_c1] at hs; exact Bool.false_ne_true hs
  · rw [k7_c2] at hs; exact Bool.false_ne_true hs

/-- `P_8^3` has no drawing with outer face `012` on the `8 × 8` grid. -/
theorem pn3_no_8x8 : ¬ ∃ pos : Fin 8 → Pt, DrawingOuter012 8 8 8 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨c, hc, hs⟩ := search_of_drawing (by norm_num) hD
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [k8_c0] at hs; exact Bool.false_ne_true hs
  · rw [k8_c1] at hs; exact Bool.false_ne_true hs
  · rw [k8_c2] at hs; exact Bool.false_ne_true hs

/-- `P_9^3` has no drawing with outer face `012` on the `9 × 10` grid. -/
theorem pn3_no_9x10 : ¬ ∃ pos : Fin 9 → Pt, DrawingOuter012 9 9 10 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨c, hc, hs⟩ := search_of_drawing (by norm_num) hD
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [k9_c0] at hs; exact Bool.false_ne_true hs
  · rw [k9_c1] at hs; exact Bool.false_ne_true hs
  · rw [k9_c2] at hs; exact Bool.false_ne_true hs

lemma DrawingOuter012.mono {n w h w' h' : ℕ} {pos : Fin n → Pt} (hD : DrawingOuter012 n w h pos)
    (hw : w ≤ w') (hh : h ≤ h') : DrawingOuter012 n w' h' pos := ⟨hD.1.mono hw hh, hD.2⟩

/-- `P_9^3` has no drawing with outer face `012` on the `9 × 9` grid. -/
theorem pn3_no_9x9 : ¬ ∃ pos : Fin 9 → Pt, DrawingOuter012 9 9 9 pos :=
  fun ⟨pos, hD⟩ => pn3_no_9x10 ⟨pos, hD.mono le_rfl (by norm_num)⟩

/-- `P_9^3` has no drawing with outer face `012` on the `10 × 9` grid. -/
theorem pn3_no_10x9 : ¬ ∃ pos : Fin 9 → Pt, DrawingOuter012 9 10 9 pos :=
  fun ⟨_, hD⟩ => pn3_no_9x10 ⟨_, hD.swap⟩

/-- **Lower bound, `3 ≤ n ≤ 9`.** Every grid on which `P_n^3` has a drawing with outer face
`012` has at least `2n + ⌊n/3⌋ - 1` grid lines. -/
theorem pn3_lower (n : ℕ) (hn : 3 ≤ n ∧ n ≤ 9) (w h : ℕ) (pos : Fin n → Pt)
    (hD : DrawingOuter012 n w h pos) : 2 * n + n / 3 - 1 ≤ w + h := by
  obtain ⟨hw, hh⟩ := n_le hD.1
  obtain ⟨h1, h2⟩ := hn
  by_contra hlt
  interval_cases n
  · omega
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : w = 6 ∧ h = 6 := by omega
    exact pn3_no_6x6 ⟨pos, hD⟩
  · obtain ⟨rfl, rfl⟩ : w = 7 ∧ h = 7 := by omega
    exact pn3_no_7x7 ⟨pos, hD⟩
  · obtain ⟨rfl, rfl⟩ : w = 8 ∧ h = 8 := by omega
    exact pn3_no_8x8 ⟨pos, hD⟩
  · rcases (show (w = 9 ∧ h = 9) ∨ (w = 9 ∧ h = 10) ∨ (w = 10 ∧ h = 9) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pn3_no_9x9 ⟨pos, hD⟩
    · exact pn3_no_9x10 ⟨pos, hD⟩
    · exact pn3_no_10x9 ⟨pos, hD⟩

/-- **Exact value, `3 ≤ n ≤ 9`.** The least number of grid lines of a grid on which `P_n^3` has
a drawing with outer face `012` is `2n + ⌊n/3⌋ - 1`. -/
theorem pn3_exact (n : ℕ) (hn : 3 ≤ n ∧ n ≤ 9) :
    (∃ w h : ℕ, w + h = 2 * n + n / 3 - 1 ∧ ∃ pos : Fin n → Pt, DrawingOuter012 n w h pos) ∧
    ∀ (w h : ℕ) (pos : Fin n → Pt), DrawingOuter012 n w h pos → 2 * n + n / 3 - 1 ≤ w + h :=
  ⟨theorem2_lines n hn.1, pn3_lower n hn⟩

end Grid

#print axioms Grid.lemma5_nested_drawing
#print axioms Grid.lemma5_drawing_nested
#print axioms Grid.lemma5
#print axioms Grid.theorem2
#print axioms Grid.theorem2_lines
#print axioms Grid.theorem2_geom
#print axioms Grid.pn3_no_6x6
#print axioms Grid.pn3_no_7x7
#print axioms Grid.pn3_no_8x8
#print axioms Grid.pn3_no_9x9
#print axioms Grid.pn3_no_9x10
#print axioms Grid.pn3_no_10x9
#print axioms Grid.pn3_lower
#print axioms Grid.pn3_exact

