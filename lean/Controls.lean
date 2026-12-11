import Mathlib.Tactic

/-!
# Section 4 controls: the octahedron, and drawings of small triangulations

See README.md in this folder. Part 1 repeats, unchanged, the definitions and general lemmas of
`B7.lean`.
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

/-! ## Part 2. A verified exhaustive search for a graph given by a Boolean adjacency test -/

/-- placed vertices: `(index, point)`, in the order of placement -/
abbrev Acc := List (ℕ × (ℕ × ℕ))

def onP (a b q : ℕ × ℕ) : Bool := onN a.1 a.2 b.1 b.2 q.1 q.2
def crossP (a b c d : ℕ × ℕ) : Bool := crossN a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2

/-- The tests for placing vertex `j` at `q` after the placed vertices `acc`, for the graph with
adjacency test `A`: vertex `0` in column `0` and in the lower half (`2y + 1 ≤ h`), distinct
columns and rows, no vertex on a non-incident edge, no crossing of a new edge with an old edge
without a common end vertex. -/
def chk (A : ℕ → ℕ → Bool) (h j : ℕ) (acc : Acc) (q : ℕ × ℕ) : Bool :=
  (!(Nat.beq j 0) || (Nat.beq q.1 0 && Nat.ble (2 * q.2 + 1) h)) &&
  acc.all (fun e => neq e.2.1 q.1 && neq e.2.2 q.2) &&
  acc.all (fun e => acc.all (fun f => !(A e.1 f.1) || !(onP e.2 f.2 q))) &&
  (acc.filter (fun d => A j d.1)).all
    (fun d => acc.all (fun t => Nat.beq t.1 d.1 || !(onP q d.2 t.2))) &&
  acc.all (fun e => acc.all (fun f => !(A e.1 f.1) || !(Nat.blt e.1 f.1) ||
    (acc.filter (fun d => A j d.1)).all
      (fun d => Nat.beq e.1 d.1 || Nat.beq f.1 d.1 || !(crossP q d.2 e.2 f.2))))

def searchY (A : ℕ → ℕ → Bool) (h j : ℕ) (rest : Acc → Bool) (acc : Acc) (x : ℕ) : Bool :=
  (List.range h).any fun y => chk A h j acc (x, y) && rest (acc ++ [(j, (x, y))])

/-- `search A w h m j acc`: can the placement `acc` of `0, ..., j-1` be extended by `m` more
vertices, each passing `chk`, on the `w × h` grid? -/
def search (A : ℕ → ℕ → Bool) (w h : ℕ) : ℕ → ℕ → Acc → Bool
  | 0, _, _ => true
  | m + 1, j, acc => (List.range w).any fun x => searchY A h j (search A w h m (j + 1)) acc x

def accOf (P : ℕ → ℕ × ℕ) (j : ℕ) : Acc := (List.range j).map fun i => (i, P i)

lemma mem_accOf {P : ℕ → ℕ × ℕ} {j i : ℕ} {q : ℕ × ℕ} :
    (i, q) ∈ accOf P j ↔ i < j ∧ q = P i := by
  simp only [accOf, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

lemma accOf_succ (P : ℕ → ℕ × ℕ) (j : ℕ) : accOf P (j + 1) = accOf P j ++ [(j, P j)] := by
  simp [accOf, List.range_succ]

lemma chk_complete (A : ℕ → ℕ → Bool) (h j : ℕ) (P : ℕ → ℕ × ℕ)
    (h0 : j = 0 → (P j).1 = 0 ∧ 2 * (P j).2 + 1 ≤ h)
    (hrc : ∀ t, t < j → (P t).1 ≠ (P j).1 ∧ (P t).2 ≠ (P j).2)
    (hon1 : ∀ a b, a < j → b < j → A a b = true → onP (P a) (P b) (P j) = false)
    (hon2 : ∀ d t, d < j → t < j → A j d = true → t ≠ d → onP (P j) (P d) (P t) = false)
    (hcr : ∀ a b d, a < j → b < j → d < j → A a b = true → A j d = true → a ≠ d → b ≠ d →
      crossP (P j) (P d) (P a) (P b) = false) :
    chk A h j (accOf P j) (P j) = true := by
  unfold chk
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hj : j = 0
    · obtain ⟨e1, e2⟩ := h0 hj
      rw [e1]
      have : Nat.ble (2 * (P j).2 + 1) h = true := by rw [Nat.ble_eq]; exact e2
      rw [this]; simp
    · have : Nat.beq j 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hj
      rw [this]; rfl
  · rintro ⟨i, q⟩ hm
    obtain ⟨hi, rfl⟩ := mem_accOf.1 hm
    obtain ⟨h1, h2⟩ := hrc i hi
    dsimp only
    exact ⟨neq_true h1, neq_true h2⟩
  · rintro ⟨i, q⟩ hm ⟨i', q'⟩ hm'
    obtain ⟨hi, rfl⟩ := mem_accOf.1 hm
    obtain ⟨hi', rfl⟩ := mem_accOf.1 hm'
    dsimp only
    by_cases ha : A i i' = true
    · rw [hon1 i i' hi hi' ha]; simp
    · rw [Bool.eq_false_iff.2 ha]; rfl
  · rintro ⟨d, qd⟩ hmd ⟨t, qt⟩ hmt
    rw [List.mem_filter] at hmd
    obtain ⟨hmd, hadj⟩ := hmd
    obtain ⟨hd, rfl⟩ := mem_accOf.1 hmd
    obtain ⟨ht, rfl⟩ := mem_accOf.1 hmt
    dsimp only at hadj ⊢
    by_cases htd : t = d
    · subst htd; simp
    · rw [hon2 d t hd ht hadj htd]; simp
  · rintro ⟨a, qa⟩ hma ⟨b, qb⟩ hmb
    obtain ⟨ha, rfl⟩ := mem_accOf.1 hma
    obtain ⟨hb, rfl⟩ := mem_accOf.1 hmb
    dsimp only
    by_cases hab : A a b = true
    · have hall : (List.filter (fun d => A j d.1) (accOf P j)).all
          (fun d => Nat.beq a d.1 || Nat.beq b d.1 || !crossP (P j) d.2 (P a) (P b)) = true := by
        rw [List.all_eq_true]
        rintro ⟨d, qd⟩ hmd
        rw [List.mem_filter] at hmd
        obtain ⟨hmd, hadj⟩ := hmd
        obtain ⟨hd, rfl⟩ := mem_accOf.1 hmd
        dsimp only at hadj ⊢
        by_cases h1 : a = d
        · subst h1; simp
        · by_cases h2 : b = d
          · subst h2; simp
          · rw [hcr a b d ha hb hd hab hadj h1 h2]; simp
      rw [hall]; simp
    · rw [Bool.eq_false_iff.2 hab]; rfl

lemma searchY_true {A : ℕ → ℕ → Bool} {h j : ℕ} {rest : Acc → Bool} {acc : Acc} {x y : ℕ}
    (hy : y < h) (hc : chk A h j acc (x, y) = true) (hr : rest (acc ++ [(j, (x, y))]) = true) :
    searchY A h j rest acc x = true := by
  simp only [searchY, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨y, hy, hc, hr⟩

theorem search_complete (A : ℕ → ℕ → Bool) (n w h : ℕ) (P : ℕ → ℕ × ℕ)
    (hP : ∀ j, j < n → (P j).1 < w ∧ (P j).2 < h ∧ chk A h j (accOf P j) (P j) = true) :
    ∀ m j, j + m = n → search A w h m j (accOf P j) = true := by
  intro m
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    intro j hj
    obtain ⟨hx, hy, hc⟩ := hP j (by omega)
    have hr := ih (j + 1) (by omega)
    rw [accOf_succ] at hr
    simp only [search, List.any_eq_true, List.mem_range]
    exact ⟨(P j).1, hx, searchY_true hy hc hr⟩

/-- If the graph on `Fin n` with adjacency test `A` has a drawing on the `w × h` grid with
vertex `0` in column `0` and in the lower half, then the search succeeds. -/
theorem search_of_drawing {n w h : ℕ} (A : ℕ → ℕ → Bool) (hn : 0 < n) {pos : Fin n → Pt}
    (hD : IsDrawing (fun u v : Fin n => A u.val v.val = true) w h pos)
    (h0 : (pos ⟨0, hn⟩).1 = 0 ∧ 2 * (pos ⟨0, hn⟩).2 + 1 ≤ h) :
    search A w h n 0 [] = true := by
  obtain ⟨g1, h2, h3, h4, h5, -⟩ := hD
  let P : ℕ → ℕ × ℕ := fun i => if hi : i < n then ((pos ⟨i, hi⟩).1.toNat, (pos ⟨i, hi⟩).2.toNat)
    else (0, 0)
  have hPc : ∀ i (hi : i < n), P i = ((pos ⟨i, hi⟩).1.toNat, (pos ⟨i, hi⟩).2.toNat) :=
    fun i hi => by simp only [P, hi, ↓reduceDIte]
  have hz : ∀ i (hi : i < n), ((P i).1 : ℤ) = (pos ⟨i, hi⟩).1 ∧ ((P i).2 : ℤ) = (pos ⟨i, hi⟩).2 := by
    intro i hi
    rw [hPc i hi]
    exact ⟨Int.toNat_of_nonneg (g1 ⟨i, hi⟩).1, Int.toNat_of_nonneg (g1 ⟨i, hi⟩).2.2.1⟩
  have hPp : ∀ i (hi : i < n), pt (P i).1 (P i).2 = pos ⟨i, hi⟩ := fun i hi =>
    Prod.ext (hz i hi).1 (hz i hi).2
  refine search_complete A n w h P ?_ n 0 (by omega)
  intro j hj
  have gj := g1 ⟨j, hj⟩
  have zj := hz j hj
  refine ⟨by omega, by omega, ?_⟩
  apply chk_complete
  · intro hj0
    subst hj0
    have := hz 0 hn
    omega
  · intro t ht
    have zt := hz t (by omega)
    have k1 := h2 ⟨t, by omega⟩ ⟨j, hj⟩ (by simp; omega)
    have k2 := h3 ⟨t, by omega⟩ ⟨j, hj⟩ (by simp; omega)
    constructor <;> omega
  · intro a b ha hb hab
    rw [← Bool.not_eq_true]
    intro hon
    have := onN_sound hon
    rw [hPp a (by omega), hPp b (by omega), hPp j hj] at this
    exact h4 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨j, hj⟩ hab (by simp; omega) (by simp; omega) this
  · intro d t hd ht hjd htd
    rw [← Bool.not_eq_true]
    intro hon
    have := onN_sound hon
    rw [hPp j hj, hPp d (by omega), hPp t (by omega)] at this
    exact h4 ⟨j, hj⟩ ⟨d, by omega⟩ ⟨t, by omega⟩ hjd (by simp; omega) (by simp; omega) this
  · intro a b d ha hb hd hab hjd had hbd
    rw [← Bool.not_eq_true]
    intro hcr
    have := crossN_sound hcr
    rw [hPp j hj, hPp d (by omega), hPp a (by omega), hPp b (by omega)] at this
    exact h5 ⟨j, hj⟩ ⟨d, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hjd hab (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega) this

lemma any_range_false {f : ℕ → Bool} {m : ℕ} (h : ∀ i, i < m → f i = false) :
    (List.range m).any f = false := by
  rw [← Bool.not_eq_true, List.any_eq_true]
  rintro ⟨i, hi, hf⟩
  rw [h i (List.mem_range.1 hi)] at hf
  exact Bool.false_ne_true hf

lemma and_false_of {a b : Bool} (h : b = false) : (a && b) = false := by rw [h, Bool.and_false]

lemma searchY_false {A : ℕ → ℕ → Bool} {h j : ℕ} {rest : Acc → Bool} {acc : Acc} {x : ℕ}
    (H : ∀ y, y < h → (chk A h j acc (x, y) && rest (acc ++ [(j, (x, y))])) = false) :
    searchY A h j rest acc x = false := any_range_false H

lemma search_false {A : ℕ → ℕ → Bool} {w h m j : ℕ} {acc : Acc}
    (H : ∀ x, x < w → searchY A h j (search A w h m (j + 1)) acc x = false) :
    search A w h (m + 1) j acc = false := any_range_false H

/-! ## Part 3. Section 4.1: the octahedron -/

/-- The octahedron `K_{2,2,2}` on `0, ..., 5`: every pair is adjacent except `01`, `23`, `45`. -/
def octB (u v : ℕ) : Bool :=
  !(Nat.beq u v) && !(Nat.beq (u / 2) (v / 2))

/-- Adjacency in the octahedron. -/
def octAdj (u v : Fin 6) : Prop := octB u.val v.val = true

instance : DecidableRel octAdj := fun u v => by unfold octAdj; infer_instance

/-- A drawing of the octahedron on the `6 × 7` grid. -/
def octPos : Fin 6 → Pt := ![(0, 0), (4, 3), (1, 1), (2, 6), (3, 4), (5, 2)]

/-- **Section 4.1.** The octahedron has a drawing on the `6 × 7` grid. -/
theorem oct_drawing_6x7 : IsDrawing octAdj 6 7 octPos := by decide +kernel

/-- Automorphisms of the octahedron moving `0` to any vertex. -/
def octAut : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], ![2, 3, 0, 1, 4, 5], ![3, 2, 1, 0, 4, 5],
    ![4, 5, 2, 3, 0, 1], ![5, 4, 2, 3, 1, 0]]

lemma octAut_spec : ∀ v : Fin 6, octAut v 0 = v ∧ Function.Injective (octAut v) ∧
    ∀ a b, octAdj a b → octAdj (octAut v a) (octAut v b) := by decide

/-- After an automorphism and a reflection, a drawing on the `6 × 6` grid has vertex `0` in
column `0` and in the lower half. -/
lemma oct_normalize {pos : Fin 6 → Pt} (hD : IsDrawing octAdj 6 6 pos) :
    ∃ pos', IsDrawing octAdj 6 6 pos' ∧ (pos' 0).1 = 0 ∧ 2 * (pos' 0).2 + 1 ≤ 6 := by
  -- some vertex is in column 0: the six columns are all used
  have g1 := hD.1
  have g2 := hD.2.1
  have hinj : Function.Injective (fun v : Fin 6 => (⟨(pos v).1.toNat, by
      have := g1 v; omega⟩ : Fin 6)) := by
    intro u v huv
    by_contra hne
    have e := congrArg Fin.val huv
    simp only at e
    have := g2 u v hne; have := g1 u; have := g1 v
    omega
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hinj) 0
  have hv0 : (pos v).1 = 0 := by
    have e := congrArg Fin.val hv
    simp only [Fin.val_zero] at e
    have := g1 v; omega
  obtain ⟨s0, sinj, sadj⟩ := octAut_spec v
  have hD1 := hD.relabel (octAut v) sinj sadj
  have h10 : (pos (octAut v 0)).1 = 0 := by rw [s0]; exact hv0
  by_cases hy : 2 * (pos (octAut v 0)).2 + 1 ≤ 6
  · exact ⟨_, hD1, h10, hy⟩
  · refine ⟨_, hD1.flipY, ?_, ?_⟩
    · simpa only [Function.comp_apply, Grid.flipY] using h10
    · simp only [Function.comp_apply, Grid.flipY]; omega
set_option maxRecDepth 100000 in
theorem oct_0_0 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_0_1 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_0_2 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_0_3 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_0_4 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_0_5 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 0))] 5 = false := by decide +kernel

theorem oct_cell_0 : (chk octB 6 0 [] (0, 0) && search octB 6 6 5 1 [(0, (0, 0))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => oct_0_0
    | 1, _ => oct_0_1
    | 2, _ => oct_0_2
    | 3, _ => oct_0_3
    | 4, _ => oct_0_4
    | 5, _ => oct_0_5
    | _ + 6, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem oct_1_0 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_1_1 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_1_2 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_1_3 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_1_4 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_1_5 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 1))] 5 = false := by decide +kernel

theorem oct_cell_1 : (chk octB 6 0 [] (0, 1) && search octB 6 6 5 1 [(0, (0, 1))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => oct_1_0
    | 1, _ => oct_1_1
    | 2, _ => oct_1_2
    | 3, _ => oct_1_3
    | 4, _ => oct_1_4
    | 5, _ => oct_1_5
    | _ + 6, hx => absurd hx (by omega)

set_option maxRecDepth 100000 in
theorem oct_2_0 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_2_1 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_2_2 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_2_3 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_2_4 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_2_5 : searchY octB 6 1 (search octB 6 6 4 2) [(0, (0, 2))] 5 = false := by decide +kernel

theorem oct_cell_2 : (chk octB 6 0 [] (0, 2) && search octB 6 6 5 1 [(0, (0, 2))]) = false :=
  and_false_of <| search_false fun x hx => match x, hx with
    | 0, _ => oct_2_0
    | 1, _ => oct_2_1
    | 2, _ => oct_2_2
    | 3, _ => oct_2_3
    | 4, _ => oct_2_4
    | 5, _ => oct_2_5
    | _ + 6, hx => absurd hx (by omega)

theorem oct_c0 : searchY octB 6 0 (search octB 6 6 5 1) [] 0 = false :=
  searchY_false fun y hy => match y, hy with
    | 0, _ => oct_cell_0
    | 1, _ => oct_cell_1
    | 2, _ => oct_cell_2
    | 3, _ => (by decide +kernel : (chk octB 6 0 [] (0, 3) && search octB 6 6 5 1 [(0, (0, 3))]) = false)
    | 4, _ => (by decide +kernel : (chk octB 6 0 [] (0, 4) && search octB 6 6 5 1 [(0, (0, 4))]) = false)
    | 5, _ => (by decide +kernel : (chk octB 6 0 [] (0, 5) && search octB 6 6 5 1 [(0, (0, 5))]) = false)
    | _ + 6, hy => absurd hy (by omega)

set_option maxRecDepth 100000 in
theorem oct_c1 : searchY octB 6 0 (search octB 6 6 5 1) [] 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_c2 : searchY octB 6 0 (search octB 6 6 5 1) [] 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_c3 : searchY octB 6 0 (search octB 6 6 5 1) [] 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_c4 : searchY octB 6 0 (search octB 6 6 5 1) [] 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem oct_c5 : searchY octB 6 0 (search octB 6 6 5 1) [] 5 = false := by decide +kernel

theorem oct_search : search octB 6 6 6 0 [] = false :=
  search_false fun x hx => match x, hx with
    | 0, _ => oct_c0
    | 1, _ => oct_c1
    | 2, _ => oct_c2
    | 3, _ => oct_c3
    | 4, _ => oct_c4
    | 5, _ => oct_c5
    | _ + 6, hx => absurd hx (by omega)

/-- **Section 4.1.** The octahedron has no drawing on the `6 × 6` grid. -/
theorem oct_no_6x6 : ¬ ∃ pos : Fin 6 → Pt, IsDrawing octAdj 6 6 pos := by
  rintro ⟨pos, hD⟩
  obtain ⟨p', hD', h1, h2⟩ := oct_normalize hD
  have := search_of_drawing octB (by norm_num) hD' ⟨h1, h2⟩
  rw [oct_search] at this
  exact Bool.false_ne_true this

/-- **Section 4.1.** The octahedron needs `13 = 2n + 1` grid lines, and `13` suffice. -/
theorem oct_lines : (∃ pos : Fin 6 → Pt, IsDrawing octAdj 6 7 pos) ∧
    ∀ (w h : ℕ) (pos : Fin 6 → Pt), IsDrawing octAdj w h pos → 13 ≤ w + h := by
  refine ⟨⟨octPos, oct_drawing_6x7⟩, fun w h pos hD => ?_⟩
  obtain ⟨hw, hh⟩ := n_le hD
  by_contra hlt
  obtain ⟨rfl, rfl⟩ : w = 6 ∧ h = 6 := by omega
  exact oct_no_6x6 ⟨pos, hD⟩

/-! ## Part 4. Section 4.2: drawings of the triangulations with at most 8 vertices on the `n × (n+1)` grid -/

/-- The graph on `Fin k` with edge list `E` (pairs of natural numbers). -/
def edgeAdj {k : ℕ} (E : List (ℕ × ℕ)) (u v : Fin k) : Prop :=
  (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E

instance {k : ℕ} (E : List (ℕ × ℕ)) : DecidableRel (edgeAdj (k := k) E) :=
  fun u v => by unfold edgeAdj; infer_instance


/-- triangulation with 3 vertices, degrees 222, stacked -/
def t3_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]
def t3_0_pos : Fin 3 → Pt := ![(0, 0), (1, 2), (2, 1)]
theorem t3_0_drawing : IsDrawing (edgeAdj (k := 3) t3_0) 3 4 t3_0_pos := by decide +kernel

/-- triangulation with 4 vertices, degrees 3333, stacked -/
def t4_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def t4_0_pos : Fin 4 → Pt := ![(0, 0), (1, 1), (2, 3), (3, 2)]
theorem t4_0_drawing : IsDrawing (edgeAdj (k := 4) t4_0) 4 5 t4_0_pos := by decide +kernel

/-- triangulation with 5 vertices, degrees 44433, stacked -/
def t5_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
def t5_0_pos : Fin 5 → Pt := ![(0, 0), (1, 5), (3, 2), (2, 3), (4, 1)]
theorem t5_0_drawing : IsDrawing (edgeAdj (k := 5) t5_0) 5 6 t5_0_pos := by decide +kernel

/-- triangulation with 6 vertices, degrees 554433, stacked -/
def t6_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5)]
def t6_0_pos : Fin 6 → Pt := ![(0, 0), (1, 6), (3, 3), (4, 2), (2, 4), (5, 1)]
theorem t6_0_drawing : IsDrawing (edgeAdj (k := 6) t6_0) 6 7 t6_0_pos := by decide +kernel

/-- triangulation with 6 vertices, degrees 444444 -/
def t6_1 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
def t6_1_pos : Fin 6 → Pt := ![(0, 0), (1, 1), (3, 4), (5, 2), (2, 6), (4, 3)]
theorem t6_1_drawing : IsDrawing (edgeAdj (k := 6) t6_1) 6 7 t6_1_pos := by decide +kernel

/-- triangulation with 7 vertices, degrees 5554443 -/
def t7_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6)]
def t7_0_pos : Fin 7 → Pt := ![(6, 0), (0, 2), (2, 7), (3, 5), (4, 3), (5, 1), (1, 4)]
theorem t7_0_drawing : IsDrawing (edgeAdj (k := 7) t7_0) 7 8 t7_0_pos := by decide +kernel

/-- triangulation with 7 vertices, degrees 5544444 -/
def t7_1 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]
def t7_1_pos : Fin 7 → Pt := ![(0, 3), (1, 7), (6, 0), (5, 1), (4, 2), (2, 5), (3, 4)]
theorem t7_1_drawing : IsDrawing (edgeAdj (k := 7) t7_1) 7 8 t7_1_pos := by decide +kernel

/-- triangulation with 7 vertices, degrees 6554433, stacked -/
def t7_2 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 6), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)]
def t7_2_pos : Fin 7 → Pt := ![(0, 5), (6, 7), (5, 6), (4, 4), (3, 2), (1, 3), (2, 0)]
theorem t7_2_drawing : IsDrawing (edgeAdj (k := 7) t7_2) 7 8 t7_2_pos := by decide +kernel

/-- triangulation with 7 vertices, degrees 6644433, stacked -/
def t7_4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)]
def t7_4_pos : Fin 7 → Pt := ![(4, 7), (6, 4), (0, 0), (1, 1), (2, 2), (3, 3), (5, 5)]
theorem t7_4_drawing : IsDrawing (edgeAdj (k := 7) t7_4) 7 8 t7_4_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 55555533 -/
def t8_0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (4, 5), (4, 6), (6, 7)]
def t8_0_pos : Fin 8 → Pt := ![(2, 0), (3, 2), (5, 5), (7, 8), (0, 4), (1, 3), (4, 6), (6, 7)]
theorem t8_0_drawing : IsDrawing (edgeAdj (k := 8) t8_0) 8 9 t8_0_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 55554444 -/
def t8_1 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7)]
def t8_1_pos : Fin 8 → Pt := ![(7, 8), (0, 3), (3, 5), (6, 7), (4, 4), (2, 0), (1, 2), (5, 6)]
theorem t8_1_drawing : IsDrawing (edgeAdj (k := 8) t8_1) 8 9 t8_1_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 66554433, stacked -/
def t8_2 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6)]
def t8_2_pos : Fin 8 → Pt := ![(7, 8), (4, 0), (6, 6), (2, 3), (1, 4), (5, 7), (0, 5), (3, 2)]
theorem t8_2_drawing : IsDrawing (edgeAdj (k := 8) t8_2) 8 9 t8_2_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 66654333, stacked -/
def t8_3 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6)]
def t8_3_pos : Fin 8 → Pt := ![(6, 5), (5, 8), (4, 6), (1, 1), (0, 0), (3, 2), (7, 4), (2, 3)]
theorem t8_3_drawing : IsDrawing (edgeAdj (k := 8) t8_3) 8 9 t8_3_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 66544443 -/
def t8_4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 7), (5, 6)]
def t8_4_pos : Fin 8 → Pt := ![(4, 8), (7, 0), (0, 3), (1, 4), (2, 5), (3, 6), (6, 2), (5, 1)]
theorem t8_4_drawing : IsDrawing (edgeAdj (k := 8) t8_4) 8 9 t8_4_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 65554443 -/
def t8_5 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7)]
def t8_5_pos : Fin 8 → Pt := ![(2, 0), (6, 7), (3, 2), (1, 3), (0, 4), (7, 8), (5, 5), (4, 6)]
theorem t8_5_drawing : IsDrawing (edgeAdj (k := 8) t8_5) 8 9 t8_5_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 65555433 -/
def t8_6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 7), (3, 4), (4, 5), (4, 7), (5, 6), (5, 7)]
def t8_6_pos : Fin 8 → Pt := ![(2, 0), (0, 4), (7, 8), (5, 5), (6, 7), (3, 2), (1, 3), (4, 6)]
theorem t8_6_drawing : IsDrawing (edgeAdj (k := 8) t8_6) 8 9 t8_6_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 66554433 -/
def t8_7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (1, 6), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7)]
def t8_7_pos : Fin 8 → Pt := ![(4, 8), (7, 0), (0, 2), (1, 3), (3, 6), (6, 1), (5, 5), (2, 4)]
theorem t8_7_drawing : IsDrawing (edgeAdj (k := 8) t8_7) 8 9 t8_7_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 66444444 -/
def t8_9 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)]
def t8_9_pos : Fin 8 → Pt := ![(0, 4), (1, 8), (7, 0), (6, 1), (5, 2), (4, 3), (2, 6), (3, 5)]
theorem t8_9_drawing : IsDrawing (edgeAdj (k := 8) t8_9) 8 9 t8_9_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 75554433, stacked -/
def t8_10 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (3, 4), (4, 5), (4, 7), (5, 6), (5, 7), (6, 7)]
def t8_10_pos : Fin 8 → Pt := ![(0, 5), (4, 4), (5, 6), (6, 7), (7, 8), (2, 0), (1, 3), (3, 2)]
theorem t8_10_drawing : IsDrawing (edgeAdj (k := 8) t8_10) 8 9 t8_10_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 76544433, stacked -/
def t8_11 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7)]
def t8_11_pos : Fin 8 → Pt := ![(0, 0), (3, 8), (1, 2), (4, 6), (5, 5), (6, 4), (2, 1), (7, 3)]
theorem t8_11_drawing : IsDrawing (edgeAdj (k := 8) t8_11) 8 9 t8_11_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 76554333, stacked -/
def t8_12 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6), (6, 7)]
def t8_12_pos : Fin 8 → Pt := ![(2, 8), (4, 2), (1, 5), (0, 4), (7, 0), (5, 3), (6, 1), (3, 6)]
theorem t8_12_drawing : IsDrawing (edgeAdj (k := 8) t8_12) 8 9 t8_12_pos := by decide +kernel

/-- triangulation with 8 vertices, degrees 77444433, stacked -/
def t8_13 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
def t8_13_pos : Fin 8 → Pt := ![(0, 0), (1, 8), (7, 1), (6, 2), (5, 3), (4, 4), (3, 5), (2, 6)]
theorem t8_13_drawing : IsDrawing (edgeAdj (k := 8) t8_13) 8 9 t8_13_pos := by decide +kernel

/-- The edge lists with 3 vertices above are simple graphs on `0, ..., 2` with
`3n - 6 = 3` edges. -/
theorem t3_simple : ∀ E ∈ ([t3_0] : List (List (ℕ × ℕ))),
    E.length = 3 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 3 := by decide

/-- The edge lists with 4 vertices above are simple graphs on `0, ..., 3` with
`3n - 6 = 6` edges. -/
theorem t4_simple : ∀ E ∈ ([t4_0] : List (List (ℕ × ℕ))),
    E.length = 6 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 4 := by decide

/-- The edge lists with 5 vertices above are simple graphs on `0, ..., 4` with
`3n - 6 = 9` edges. -/
theorem t5_simple : ∀ E ∈ ([t5_0] : List (List (ℕ × ℕ))),
    E.length = 9 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 5 := by decide

/-- The edge lists with 6 vertices above are simple graphs on `0, ..., 5` with
`3n - 6 = 12` edges. -/
theorem t6_simple : ∀ E ∈ ([t6_0, t6_1] : List (List (ℕ × ℕ))),
    E.length = 12 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 6 := by decide

/-- The edge lists with 7 vertices above are simple graphs on `0, ..., 6` with
`3n - 6 = 15` edges. -/
theorem t7_simple : ∀ E ∈ ([t7_0, t7_1, t7_2, t7_4] : List (List (ℕ × ℕ))),
    E.length = 15 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 7 := by decide

/-- The edge lists with 8 vertices above are simple graphs on `0, ..., 7` with
`3n - 6 = 18` edges. -/
theorem t8_simple : ∀ E ∈ ([t8_0, t8_1, t8_2, t8_3, t8_4, t8_5, t8_6, t8_7, t8_9, t8_10, t8_11, t8_12, t8_13] : List (List (ℕ × ℕ))),
    E.length = 18 ∧ E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 8 := by decide

end Grid

#print axioms Grid.oct_drawing_6x7
#print axioms Grid.oct_no_6x6
#print axioms Grid.oct_lines
#print axioms Grid.t3_0_drawing
#print axioms Grid.t3_simple
#print axioms Grid.t4_0_drawing
#print axioms Grid.t4_simple
#print axioms Grid.t5_0_drawing
#print axioms Grid.t5_simple
#print axioms Grid.t6_0_drawing
#print axioms Grid.t6_1_drawing
#print axioms Grid.t6_simple
#print axioms Grid.t7_0_drawing
#print axioms Grid.t7_1_drawing
#print axioms Grid.t7_2_drawing
#print axioms Grid.t7_4_drawing
#print axioms Grid.t7_simple
#print axioms Grid.t8_0_drawing
#print axioms Grid.t8_1_drawing
#print axioms Grid.t8_2_drawing
#print axioms Grid.t8_3_drawing
#print axioms Grid.t8_4_drawing
#print axioms Grid.t8_5_drawing
#print axioms Grid.t8_6_drawing
#print axioms Grid.t8_7_drawing
#print axioms Grid.t8_9_drawing
#print axioms Grid.t8_10_drawing
#print axioms Grid.t8_11_drawing
#print axioms Grid.t8_12_drawing
#print axioms Grid.t8_13_drawing
#print axioms Grid.t8_simple
