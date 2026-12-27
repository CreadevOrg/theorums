/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
/-
# cirinhep/2 — two unit circles in a regular heptagon

The value is `2 tan (pi / 7) (1 + cos (pi / 7) / sin (3 pi / 7))`, which is the record's own closed
form `-2 - 4 c + 8 c ^ 2 + 8 s + 8 s c - 16 s c ^ 2` (`c = cos (pi / 7)`, `s = sin (pi / 7)`); the
difference between the two is a multiple of the pinned cubic `8 c ^ 3 - 4 c ^ 2 - 4 c + 1`.

`cos (pi / 7)` is pinned twice, since it has no nested-radical form: a decimal box
`0.89 < cos (pi / 7) < 0.91` from `Real.cos_bound`, and the cubic from Chebyshev's `T 7`. The box
separates the three roots of the cubic, and everything downstream is `nlinarith` on those two facts
plus `1 + cos (2 pi / 7) = 2 cos (pi / 7) ^ 2`.

The lower bound is the pentagon's support-function argument with `k = 7`: erode the heptagon by the
unit disk, bound the width of the eroded heptagon in every direction by `rho / cos (pi / 7)` times
the largest vertex product (`hep_width`, via the cone of two adjacent normals and the recursion
`n (j + 2) = 2 cos (2 pi / 7) n (j + 1) - n j`), and read the diameter off two opposite applications
of it. The arrangement puts the two centres at the ends of the longest diagonal of the eroded
heptagon.
-/

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- The regular polygon with `k` sides of length `side`, without its border: the points
that are, in the direction of each side, closer to the centre than that side. -/
def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

noncomputable section

/-! ### Points by coordinates -/

/-- The point with coordinates `a` and `b`. -/
def pt (a b : ℝ) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) b

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by
  simp [pt, PiLp.add_apply]

@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by
  simp [pt, PiLp.add_apply]

lemma pt_eq_iff (a b c d : ℝ) : pt a b = pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by rw [← pt_zero a b, h, pt_zero], by rw [← pt_one a b, h, pt_one]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, sq]

lemma dist_sq_eq (q c : ℝ²) : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, sq]

/-! ### The scalar product, in coordinates -/

/-- The scalar product of two points of the plane. -/
def dot (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

lemma dot_comm (u v : ℝ²) : dot u v = dot v u := by
  simp [dot]; ring

lemma dot_self_eq (u : ℝ²) : dot u u = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_coords]; simp only [dot]; ring

lemma dot_add_left (u w v : ℝ²) : dot (u + w) v = dot u v + dot w v := by
  simp [dot, PiLp.add_apply]; ring

lemma dot_smul_left (a : ℝ) (u v : ℝ²) : dot (a • u) v = a * dot u v := by
  simp [dot, PiLp.smul_apply]; ring

lemma dot_neg_left (u v : ℝ²) : dot (-u) v = -dot u v := by
  simp [dot, PiLp.neg_apply]; ring

lemma dot_sub_right (u v w : ℝ²) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, PiLp.sub_apply]; ring

lemma dot_comb (a b : ℝ) (p q x : ℝ²) :
    dot (a • p + b • q) x = a * dot p x + b * dot q x := by
  rw [dot_add_left, dot_smul_left, dot_smul_left]

lemma dot_eq_inner (u v : ℝ²) : dot u v = inner ℝ u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Cauchy-Schwarz in the plane. -/
lemma dot_le_norm_mul (u v : ℝ²) : dot u v ≤ ‖u‖ * ‖v‖ := by
  rw [dot_eq_inner]
  calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
    _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
/-! ### Pinning `cos (pi / 7)`

The heptagon is the first polygon whose cosine has no nested-radical form: `cos (pi / 7)` is a root
of `8 x ^ 3 - 4 x ^ 2 - 4 x + 1` and nothing shorter. So the constant is pinned twice, and every
later step has to work from these two facts rather than from a closed form:

* a decimal box, `0.89 < cos (pi / 7) < 0.91`, from `Real.cos_bound` and the decimal bounds on `pi`;
* the cubic, from Chebyshev's `T 7` evaluated at `cos (pi / 7)`: `T 7 x + 1` factors as
  `(x + 1) * (8 x ^ 3 - 4 x ^ 2 - 4 x + 1) ^ 2`, and `T 7 (cos (pi / 7)) = cos pi = -1`, so the
  cubic vanishes at `cos (pi / 7)` (whose roots, in other words, are `cos (pi / 7)`,
  `cos (3 pi / 7)` and `cos (5 pi / 7)`).

The box separates the three roots, which is what makes the cubic usable: the root in `(0.89, 0.91)`
is `cos (pi / 7)`, the root in `(0.22, 0.23)` is `cos (3 pi / 7)` and the negative root is
`cos (5 pi / 7)`. -/

/-- The decimal box: `cos (pi / 7) = 0.9009688679...` -/
lemma cos7_box : (0.89 : ℝ) < Real.cos (Real.pi / 7) ∧ Real.cos (Real.pi / 7) < 0.91 := by
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hx0 : (0 : ℝ) ≤ Real.pi / 7 := by positivity
  have hxn : |Real.pi / 7| = Real.pi / 7 := abs_of_nonneg hx0
  have hx1 : Real.pi / 7 ≤ 0.4488 := by linarith [Real.pi_gt_d6]
  have hx0' : 0.44879 ≤ Real.pi / 7 := by linarith [Real.pi_gt_d6]
  have hx2 : (Real.pi / 7) ^ 2 ≤ 0.20143 := by
    nlinarith [sq_nonneg (Real.pi / 7 - 0.4488), hx0, hx1]
  have hx2' : 0.20141 ≤ (Real.pi / 7) ^ 2 := by
    nlinarith [sq_nonneg (Real.pi / 7 - 0.44879), hx0', hx1]
  have hx4 : (Real.pi / 7) ^ 4 ≤ 0.04058 := by
    nlinarith [sq_nonneg (Real.pi / 7 ^ 2 - 0.20143), hx2, hx0]
  have hb := Real.cos_bound (x := Real.pi / 7) (by rw [hxn]; linarith)
  rw [hxn] at hb
  have h1' := (abs_le.1 hb).1
  have h2' := (abs_le.1 hb).2
  constructor <;> nlinarith [h1', h2', hx2, hx2', hx4]

/-- `T 7` unfolded once: `T (n + 2) = 2 X T (n + 1) - T n` down to `T 0` and `T 1`. -/
lemma T7eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 7).eval x = 64 * x ^ 7 - 112 * x ^ 5 + 56 * x ^ 3 - 7 * x := by
  have h7 : Polynomial.Chebyshev.T ℝ 7
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 6 - Polynomial.Chebyshev.T ℝ 5 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 5
  have h6 : Polynomial.Chebyshev.T ℝ 6
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 5 - Polynomial.Chebyshev.T ℝ 4 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 4
  have h5 : Polynomial.Chebyshev.T ℝ 5
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 4 - Polynomial.Chebyshev.T ℝ 3 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 3
  have h4 : Polynomial.Chebyshev.T ℝ 4
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 3 - Polynomial.Chebyshev.T ℝ 2 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 2
  have h3 : Polynomial.Chebyshev.T ℝ 3
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 2 - Polynomial.Chebyshev.T ℝ 1 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 1
  have h2 : Polynomial.Chebyshev.T ℝ 2
      = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 1 - Polynomial.Chebyshev.T ℝ 0 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 0
  have h1 : Polynomial.Chebyshev.T ℝ 1 = Polynomial.X := Polynomial.Chebyshev.T.eq_2 ℝ
  have h0 : Polynomial.Chebyshev.T ℝ 0 = 1 := Polynomial.Chebyshev.T.eq_1 ℝ
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  simp
  ring

/-- `T 7 + 1` is a square times `x + 1`: its roots are `-1` and the three sines of the heptagon. -/
lemma T7_factor (x : ℝ) :
    (x + 1) * (8 * x ^ 3 - 4 * x ^ 2 - 4 * x + 1) ^ 2
      = 64 * x ^ 7 - 112 * x ^ 5 + 56 * x ^ 3 - 7 * x + 1 := by
  ring

/-- Chebyshev at the heptagon's seventh root of unity: `T 7 (cos (pi / 7)) = cos pi`. -/
lemma T7_at_cos7 : (Polynomial.Chebyshev.T ℝ 7).eval (Real.cos (Real.pi / 7)) = -1 := by
  have h : (Polynomial.Chebyshev.T ℝ 7).eval (Real.cos (Real.pi / 7))
      = Real.cos ((7 : ℤ) * (Real.pi / 7)) := Polynomial.Chebyshev.T_real_cos ..
  rw [h, show (7 : ℤ) * (Real.pi / 7) = Real.pi by push_cast; ring]
  exact Real.cos_pi

/-- The cubic pin. -/
lemma cos7_cubic :
    8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2
      - 4 * Real.cos (Real.pi / 7) + 1 = 0 := by
  have hT := T7_at_cos7
  rw [T7eval] at hT
  have hfac : (Real.cos (Real.pi / 7) + 1)
      * (8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2
          - 4 * Real.cos (Real.pi / 7) + 1) ^ 2 = 0 := by
    rw [T7_factor]
    linarith
  have hc1 : Real.cos (Real.pi / 7) + 1 ≠ 0 := by
    have h := cos7_box.1
    linarith
  rcases mul_eq_zero.1 hfac with h | h
  · exact absurd h hc1
  · nlinarith [sq_nonneg (8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2
      - 4 * Real.cos (Real.pi / 7) + 1), h]

lemma cos7_pos : (0 : ℝ) < Real.cos (Real.pi / 7) := by
  have := cos7_box.1
  linarith

lemma cos7_lt_one : Real.cos (Real.pi / 7) < 1 := by
  have := cos7_box.2
  linarith

/-- `cos (2 pi / 7) = 0.6234...` is positive: it is the cosine of an angle in the first quadrant. -/
lemma cos14_pos : (0 : ℝ) < Real.cos (2 * Real.pi / 7) := by
  refine Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma cos14_lt_one : Real.cos (2 * Real.pi / 7) < 1 := by
  have h : (0 : ℝ) < 2 * Real.pi / 7 := by positivity
  calc Real.cos (2 * Real.pi / 7) < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by nlinarith [Real.pi_pos]) h
    _ = 1 := Real.cos_zero

/-- The half-angle pin, and the only relation between `cos (pi / 7)` and `cos (2 pi / 7)` the
support argument needs: `1 + cos (2 pi / 7) = 2 cos (pi / 7) ^ 2`. -/
lemma one_add_cos14 : 1 + Real.cos (2 * Real.pi / 7) = 2 * Real.cos (Real.pi / 7) ^ 2 := by
  have h := Real.cos_two_mul (Real.pi / 7)
  rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at h
  linarith

/-- The cone arithmetic lives on `1 - c ^ 2`, so it needs `c = cos (2 pi / 7)` to be less than one. -/
lemma one_sub_cos14_sq_pos : (0 : ℝ) < 1 - Real.cos (2 * Real.pi / 7) ^ 2 := by
  have h1 := cos14_pos
  have h2 := cos14_lt_one
  nlinarith


/-! ### Unit vectors at an angle

The heptagon's seven normals are the unit vectors at the angles `2 pi i / 7`, and its seven vertex
directions are the unit vectors halfway between consecutive normals, at `2 pi i / 7 + pi / 7`. Both
are written through `dir`, and every trigonometric fact they need is proved once for `dir` and then
instantiated: no angle is ever evaluated at a heptagon index by hand.
-/

/-- The recursion of the cosine of a double step. -/
lemma cos_step (a d : ℝ) :
    Real.cos (a + 2 * d) = 2 * Real.cos d * Real.cos (a + d) - Real.cos a := by
  rw [show a + 2 * d = (a + d) + d by ring, Real.cos_add,
    show a = (a + d) - d by ring, Real.cos_sub]
  ring

/-- The recursion of the sine of a double step. -/
lemma sin_step (a d : ℝ) :
    Real.sin (a + 2 * d) = 2 * Real.cos d * Real.sin (a + d) - Real.sin a := by
  rw [show a + 2 * d = (a + d) + d by ring, Real.sin_add,
    show a = (a + d) - d by ring, Real.sin_sub]
  ring

/-- The unit vector at angle `θ`. -/
noncomputable def dir (θ : ℝ) : ℝ² := pt (Real.cos θ) (Real.sin θ)

lemma dir_period (θ : ℝ) : dir (θ + 2 * Real.pi) = dir θ := by
  ext k
  fin_cases k
  · simp [dir, pt, Real.cos_add_two_pi]
  · simp [dir, pt, Real.sin_add_two_pi]

/-- The sum of two unit vectors is twice the cosine of half the angle between them, in the
direction of the bisector. -/
lemma dir_add (a b : ℝ) :
    dir a + dir b = (2 * Real.cos ((a - b) / 2)) • dir ((a + b) / 2) := by
  ext k
  fin_cases k
  · simp [dir, pt, Real.cos_add_cos]
    ring
  · simp [dir, pt, Real.sin_add_sin]
    ring

/-- The recursion of the unit vectors: two steps of angle `d` is `2 cos d` times one step of `d`,
minus the start. -/
lemma dir_step (a d : ℝ) : dir (a + 2 * d) = (2 * Real.cos d) • dir (a + d) - dir a := by
  ext k
  fin_cases k
  · simp [dir, pt, cos_step]
  · simp [dir, pt, sin_step]

/-- The scalar product of two unit vectors is the cosine of the angle between them. -/
lemma dir_dot (a b : ℝ) : dot (dir a) (dir b) = Real.cos (a - b) := by
  simp [dot, dir, pt, Real.cos_sub]

/-- The signed area of two unit vectors is the sine of the angle between them. -/
lemma dir_det (a b : ℝ) : dir a 0 * dir b 1 - dir a 1 * dir b 0 = Real.sin (b - a) := by
  simp [dir, pt]
  rw [Real.sin_sub]
  ring

/-- The cosine of `6 pi / 7`: the extreme cosine of the seven vertex directions. -/
lemma cos_six_pi_div_seven_neg : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
  rw [show 6 * Real.pi / 7 = Real.pi - Real.pi / 7 by ring, Real.cos_pi_sub]

/-- Two unit vectors whose angle has cosine at least `cos (6 pi / 7)` are at most the heptagon's
longest diagonal apart. -/
lemma dir_dist (a b : ℝ) (h : Real.cos (6 * Real.pi / 7) ≤ Real.cos (a - b)) :
    ‖dir a - dir b‖ ≤ 2 * Real.sin (3 * Real.pi / 7) := by
  have hsq : ‖dir a - dir b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
    rw [norm_sq_eq_coords]
    simp only [dir, pt_zero, pt_one, PiLp.sub_apply]
    nlinarith [Real.cos_sub a b, Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]
  have hval : 2 - 2 * Real.cos (6 * Real.pi / 7) = (2 * Real.sin (3 * Real.pi / 7)) ^ 2 := by
    rw [show 6 * Real.pi / 7 = 2 * (3 * Real.pi / 7) by ring, Real.cos_two_mul']
    nlinarith [Real.cos_sq_add_sin_sq (3 * Real.pi / 7)]
  have hle : ‖dir a - dir b‖ ^ 2 ≤ (2 * Real.sin (3 * Real.pi / 7)) ^ 2 := by
    rw [hsq, ← hval]
    linarith
  have hnn : (0 : ℝ) ≤ ‖dir a - dir b‖ := norm_nonneg _
  have hm : (0 : ℝ) ≤ 2 * Real.sin (3 * Real.pi / 7) :=
    le_of_lt (mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])))
  rw [sq_le_sq] at hle
  rwa [abs_of_nonneg hnn, abs_of_nonneg hm] at hle

/-! ### The normals and the vertex directions, indexed by integers -/

/-- The unit normal at angle `2 pi m / 7`. -/
noncomputable def Nz (m : ℤ) : ℝ² := dir (2 * Real.pi * m / 7)

/-- The unit vertex direction at angle `2 pi m / 7 + pi / 7`. -/
noncomputable def Vz (m : ℤ) : ℝ² := dir (2 * Real.pi * m / 7 + Real.pi / 7)

/-- The outward unit normal of side `i` of the heptagon inscribed in the unit circle. -/
noncomputable def Nvec (i : Fin 7) : ℝ² := Nz ((i : ℕ) : ℤ)

/-- The vertex direction between the sides `i` and `i + 1`; it is a unit vector. -/
noncomputable def Vvec (i : Fin 7) : ℝ² := Vz ((i : ℕ) : ℤ)

lemma Nz_period (m : ℤ) : Nz (m + 7) = Nz m := by
  rw [Nz, Nz,
    show 2 * Real.pi * ((m + 7 : ℤ) : ℝ) / 7 = 2 * Real.pi * m / 7 + 2 * Real.pi by
      push_cast; ring]
  exact dir_period _

@[simp] lemma Nvec_zero : Nvec 0 = pt 1 0 := by
  simp [Nvec, Nz, dir, pt]

@[simp] lemma Vvec_zero : Vvec 0 = pt (Real.cos (Real.pi / 7)) (Real.sin (Real.pi / 7)) := by
  simp [Vvec, Vz, dir, pt]

lemma Nvec_succ (j : Fin 7) : Nvec (j + 1) = Nz (((j : ℕ) : ℤ) + 1) := by
  unfold Nvec
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change Nz (0 : ℤ) = Nz (((6 : ℕ) : ℤ) + 1)
    rw [show ((6 : ℕ) : ℤ) + 1 = 0 + 7 by norm_num, Nz_period]

lemma Nvec_add_two (j : Fin 7) : Nvec (j + 2) = Nz (((j : ℕ) : ℤ) + 2) := by
  unfold Nvec
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change Nz (0 : ℤ) = Nz (((5 : ℕ) : ℤ) + 2)
    rw [show ((5 : ℕ) : ℤ) + 2 = 0 + 7 by norm_num, Nz_period]
  · change Nz (1 : ℤ) = Nz (((6 : ℕ) : ℤ) + 2)
    rw [show ((6 : ℕ) : ℤ) + 2 = 1 + 7 by norm_num, Nz_period]

lemma Nvec_sub_one (j : Fin 7) : Nvec (j - 1) = Nz (((j : ℕ) : ℤ) - 1) := by
  unfold Nvec
  fin_cases j
  · change Nz (6 : ℤ) = Nz (((0 : ℕ) : ℤ) - 1)
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, show (6 : ℤ) = -1 + 7 by norm_num]
    exact Nz_period (-1)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

lemma Nz_self (m : ℤ) : dot (Nz m) (Nz m) = 1 := by
  rw [Nz, dir_dot, show 2 * Real.pi * m / 7 - 2 * Real.pi * m / 7 = 0 by ring, Real.cos_zero]

lemma Nz_succ_dot (m : ℤ) : dot (Nz m) (Nz (m + 1)) = Real.cos (2 * Real.pi / 7) := by
  rw [Nz, Nz, dir_dot,
    show 2 * Real.pi * m / 7 - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) / 7 = -(2 * Real.pi / 7) by
      push_cast; ring,
    Real.cos_neg]

lemma Nz_det (m : ℤ) :
    Nz m 0 * Nz (m + 1) 1 - Nz m 1 * Nz (m + 1) 0 = Real.sin (2 * Real.pi / 7) := by
  rw [Nz, Nz, dir_det,
    show 2 * Real.pi * ((m + 1 : ℤ) : ℝ) / 7 - 2 * Real.pi * m / 7 = 2 * Real.pi / 7 by
      push_cast; ring]

lemma Nz_step (m : ℤ) :
    Nz (m + 2) = (2 * Real.cos (2 * Real.pi / 7)) • Nz (m + 1) - Nz m := by
  rw [Nz, Nz, Nz,
    show 2 * Real.pi * ((m + 2 : ℤ) : ℝ) / 7 = 2 * Real.pi * m / 7 + 2 * (2 * Real.pi / 7) by
      push_cast; ring,
    show 2 * Real.pi * ((m + 1 : ℤ) : ℝ) / 7 = 2 * Real.pi * m / 7 + 2 * Real.pi / 7 by
      push_cast; ring]
  exact dir_step _ _

lemma Nz_step_back (m : ℤ) :
    Nz (m - 1) = (2 * Real.cos (2 * Real.pi / 7)) • Nz m - Nz (m + 1) := by
  have h := Nz_step (m - 1)
  rw [show (m - 1 + 2 : ℤ) = m + 1 by ring, show (m - 1 + 1 : ℤ) = m by ring] at h
  rw [eq_sub_iff_add_eq] at h ⊢
  rw [add_comm]
  exact h

/-- The seven normals add up to twice the cosine of the half angle, times the vertex direction. -/
lemma NV (j : Fin 7) :
    Nvec j + Nvec (j + 1) = (2 * Real.cos (Real.pi / 7)) • Vvec j := by
  set m : ℤ := ((j : ℕ) : ℤ) with hm
  rw [Nvec_succ]
  unfold Nvec Vvec Nz Vz
  rw [dir_add,
    show (2 * Real.pi * (m : ℝ) / 7 - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) / 7) / 2
        = -(Real.pi / 7) by push_cast; ring,
    Real.cos_neg,
    show (2 * Real.pi * (m : ℝ) / 7 + 2 * Real.pi * ((m + 1 : ℤ) : ℝ) / 7) / 2
        = 2 * Real.pi * (m : ℝ) / 7 + Real.pi / 7 by push_cast; ring]


/-! ### Bilinear helpers for the scalar product -/

lemma dot_smul_right (u : ℝ²) (a : ℝ) (v : ℝ²) : dot u (a • v) = a * dot u v := by
  simp [dot, PiLp.smul_apply]; ring

lemma pt_coords (w : ℝ²) : pt (w 0) (w 1) = w := by
  ext k
  fin_cases k <;> simp [pt]

lemma dot_add_right (u v w : ℝ²) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, PiLp.add_apply]; ring

lemma dot_sub_left (u v w : ℝ²) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, PiLp.sub_apply]; ring

/-- A vector in the plane orthogonal to two independent vectors is zero. -/
lemma eq_zero_of_dot_eq_zero {w p q : ℝ²} (h1 : dot w p = 0) (h2 : dot w q = 0)
    (hd : p 0 * q 1 - p 1 * q 0 ≠ 0) : w = 0 := by
  have h0 : (p 0 * q 1 - p 1 * q 0) * w 0 = 0 := by
    rw [dot] at h1 h2
    linear_combination (q 1) * h1 - (p 1) * h2
  have h1' : (p 0 * q 1 - p 1 * q 0) * w 1 = 0 := by
    rw [dot] at h1 h2
    linear_combination (p 0) * h2 - (q 0) * h1
  have hw0 : w 0 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hd
    · exact h
  have hw1 : w 1 = 0 := by
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd h hd
    · exact h
  calc w = pt (w 0) (w 1) := (pt_coords w).symm
    _ = pt 0 0 := by rw [hw0, hw1]
    _ = 0 := by ext k; fin_cases k <;> simp [pt]

lemma dot_neg_right (u v : ℝ²) : dot u (-v) = -dot u v := by
  simp [dot, PiLp.neg_apply]; ring
lemma dot_le_dist {u v : ℝ²} (hu : dot u u = 1) : dot u v ≤ ‖v‖ := by
  have h1 := dot_le_norm_mul u v
  have h2 : ‖u‖ = 1 := by
    have h := dot_self_eq u
    rw [hu] at h
    nlinarith [norm_nonneg u]
  rwa [h2, one_mul] at h1


/-! ### Passing the integer-indexed facts to the `Fin 7` indices -/

lemma Nself (j : Fin 7) : dot (Nvec j) (Nvec j) = 1 := by
  have h := Nz_self (((j : ℕ)) : ℤ)
  simpa [Nvec] using h

lemma Nsucc (j : Fin 7) : dot (Nvec j) (Nvec (j + 1)) = Real.cos (2 * Real.pi / 7) := by
  set m : ℤ := (((j : ℕ)) : ℤ) with hm
  rw [Nvec_succ]
  have h := Nz_succ_dot m
  simpa [Nvec] using h

lemma Ndet (j : Fin 7) :
    Nvec j 0 * Nvec (j + 1) 1 - Nvec j 1 * Nvec (j + 1) 0 = Real.sin (2 * Real.pi / 7) := by
  set m : ℤ := (((j : ℕ)) : ℤ) with hm
  rw [Nvec_succ]
  have h := Nz_det m
  simpa [Nvec] using h

lemma fin_add_two (j : Fin 7) : ((j + 1) + 1) = j + 2 := by fin_cases j <;> rfl
lemma fin_sub_add_one (j : Fin 7) : ((j - 1) + 1) = j := by fin_cases j <;> rfl

/-- The vertex direction in terms of the two normals. -/
lemma dotV (u : ℝ²) (j : Fin 7) :
    Real.cos (Real.pi / 7) * dot u (Vvec j)
      = (dot u (Nvec j) + dot u (Nvec (j + 1))) / 2 := by
  have h := congrArg (fun v => dot u v) (NV j)
  simp only [dot_add_right, dot_smul_right] at h
  linarith

lemma dotN2 (u : ℝ²) (j : Fin 7) :
    dot u (Nvec (j + 2))
      = 2 * Real.cos (2 * Real.pi / 7) * dot u (Nvec (j + 1)) - dot u (Nvec j) := by
  have h := Nz_step (((j : ℕ)) : ℤ)
  rw [Nvec_add_two, Nvec_succ, h, dot_sub_right, dot_smul_right]
  rfl

lemma dotN0 (u : ℝ²) (j : Fin 7) :
    dot u (Nvec (j - 1))
      = 2 * Real.cos (2 * Real.pi / 7) * dot u (Nvec j) - dot u (Nvec (j + 1)) := by
  have h := Nz_step_back (((j : ℕ)) : ℤ)
  rw [Nvec_sub_one, Nvec_succ, h, dot_sub_right, dot_smul_right]
  rfl

/-! ### The width of the eroded heptagon -/

/-- **The support bound for a regular heptagon.** A point whose seven scalar products with the
normals are at most `rho` has scalar product at most `rho / cos (pi / 7)` times the largest vertex
product. -/
theorem hep_width {rho : ℝ} {u x : ℝ²} (hu : dot u u = 1)
    (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho) :
    ∃ j : Fin 7, (∀ i : Fin 7, dot u (Vvec i) ≤ dot u (Vvec j)) ∧
      Real.cos (Real.pi / 7) * dot u x ≤ rho * dot u (Vvec j) := by
  obtain ⟨j, -, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    (fun i => dot u (Vvec i)) ⟨0, Finset.mem_univ 0⟩
  refine ⟨j, fun i => hjmax i (Finset.mem_univ i), ?_⟩
  set c : ℝ := Real.cos (2 * Real.pi / 7) with hc
  set k : ℝ := Real.cos (Real.pi / 7) with hk
  set X : ℝ := dot u (Nvec j) with hX
  set Y : ℝ := dot u (Nvec (j + 1)) with hY
  set a : ℝ := (X - c * Y) / (1 - c ^ 2) with ha
  set b : ℝ := (Y - c * X) / (1 - c ^ 2) with hb
  have hden : (0 : ℝ) < 1 - c ^ 2 := by rw [hc]; exact one_sub_cos14_sq_pos
  have hkpos : (0 : ℝ) < k := by rw [hk]; exact cos7_pos
  have hXX : a + c * b = X := by
    rw [ha, hb]; field_simp; ring
  have hYY : b + c * a = Y := by
    rw [ha, hb]; field_simp; ring
  have hkey : X - c * Y = a * (1 - c ^ 2) := by
    rw [ha]; field_simp
  have hkey' : Y - c * X = b * (1 - c ^ 2) := by
    rw [hb]; field_simp
  -- the two cone coefficients are nonnegative
  have ha0 : 0 ≤ a := by
    have hv : 0 ≤ dot u (Vvec j) - dot u (Vvec (j + 1)) := by
      have hle := hjmax (j + 1) (Finset.mem_univ _)
      linarith
    have hkey1 : k * (dot u (Vvec j) - dot u (Vvec (j + 1))) = X - c * Y := by
      rw [hk, mul_sub, dotV u j, dotV u (j + 1), fin_add_two j, dotN2 u j]
      field_simp
      ring
    have hpos : 0 ≤ X - c * Y := by
      rw [← hkey1]
      exact mul_nonneg hkpos.le hv
    rw [hkey] at hpos
    nlinarith [hpos, hden]
  have hb0 : 0 ≤ b := by
    have hv : 0 ≤ dot u (Vvec j) - dot u (Vvec (j - 1)) := by
      have hle := hjmax (j - 1) (Finset.mem_univ _)
      linarith
    have hkey1 : k * (dot u (Vvec j) - dot u (Vvec (j - 1))) = Y - c * X := by
      rw [hk, mul_sub, dotV u j, dotV u (j - 1), fin_sub_add_one j, dotN0 u j]
      field_simp
      ring
    have hpos : 0 ≤ Y - c * X := by
      rw [← hkey1]
      exact mul_nonneg hkpos.le hv
    rw [hkey'] at hpos
    nlinarith [hpos, hden]
  -- `u` is the cone combination of the two normals
  have hdet : Nvec j 0 * Nvec (j + 1) 1 - Nvec j 1 * Nvec (j + 1) 0 ≠ 0 := by
    rw [Ndet j]
    have hspos : (0 : ℝ) < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    linarith
  have hcomb : u = a • Nvec j + b • Nvec (j + 1) := by
    have h1 : dot (u - (a • Nvec j + b • Nvec (j + 1))) (Nvec j) = 0 := by
      rw [dot_sub_left, dot_comb, Nself j, dot_comm (Nvec (j + 1)) (Nvec j), Nsucc j]
      linear_combination -hXX
    have h2 : dot (u - (a • Nvec j + b • Nvec (j + 1))) (Nvec (j + 1)) = 0 := by
      rw [dot_sub_left, dot_comb, Nsucc j, Nself (j + 1), ← hY]
      linear_combination -hYY
    have hzero := eq_zero_of_dot_eq_zero h1 h2 hdet
    rw [sub_eq_zero] at hzero
    exact hzero
  -- the bound on the scalar product of `x`
  have hux : dot u x = a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x := by
    rw [hcomb, dot_comb]
  have hsum : (a + b) * (1 + c) = X + Y := by
    have h1 : (a + b) * (1 + c) = a + c * b + (b + c * a) := by ring
    rw [h1, hXX, hYY]
  have hXY : X + Y = 2 * k * dot u (Vvec j) := by
    have h2 := dotV u j
    linarith
  have h1c : 1 + c = 2 * k * k := by
    rw [hc, hk]
    have h := one_add_cos14
    linarith
  have hab : a + b = dot u (Vvec j) / k := by
    rw [eq_div_iff (ne_of_gt hkpos)]
    have hstep : ((a + b) * k) * (2 * k) = dot u (Vvec j) * (2 * k) := by
      nlinarith [hsum, hXY, h1c]
    exact mul_right_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < 2 * k)) hstep
  have hle : a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x ≤ (a + b) * rho := by
    have h1 := mul_le_mul_of_nonneg_left (hx j) ha0
    have h2 := mul_le_mul_of_nonneg_left (hx (j + 1)) hb0
    rw [add_mul]
    linarith
  have hk_ab : k * (a + b) = dot u (Vvec j) := by
    rw [hab]
    field_simp
  calc k * dot u x
      = k * (a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x) := by rw [hux]
    _ ≤ k * ((a + b) * rho) := mul_le_mul_of_nonneg_left hle hkpos.le
    _ = rho * dot u (Vvec j) := by rw [← mul_assoc, hk_ab]; ring

/-- Comparison with `cos (6 pi / 7)`: an angle of absolute value at most `6 pi / 7` has cosine at
least it. -/
lemma cos_le_cos_pi7_of_abs {x : ℝ} (hx : |x| ≤ 6 * Real.pi / 7) :
    Real.cos (6 * Real.pi / 7) ≤ Real.cos x := by
  have h2 : Real.cos x = Real.cos |x| := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by linarith), Real.cos_neg]
  rw [h2]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by nlinarith [Real.pi_pos]) hx

/-- The angle of a vertex direction, with the index cast straight from `ℕ` to `ℝ`. -/
lemma Vvec_angle (j : Fin 7) :
    Vvec j = dir (2 * Real.pi * ((j : ℕ) : ℝ) / 7 + Real.pi / 7) := by
  rw [Vvec, Vz]
  congr 1

/-- The cosine of a multiple of `2 pi / 7` is at least `cos (6 pi / 7)`: the extreme value is at
`3` and `4` steps. -/
lemma cos_seven_step (t : ℕ) (ht : t ≤ 6) :
    Real.cos (6 * Real.pi / 7) ≤ Real.cos (2 * Real.pi * (t : ℝ) / 7) := by
  by_cases h3 : t ≤ 3
  · have ht3 : (t : ℝ) ≤ 3 := by exact_mod_cast h3
    have hle : 2 * Real.pi * (t : ℝ) / 7 ≤ 6 * Real.pi / 7 := by nlinarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hle
  · have ht4 : 4 ≤ t := by omega
    set u : ℕ := 7 - t with hu
    have hut : t + u = 7 := by omega
    have hu3 : (u : ℝ) ≤ 3 := by
      have : u ≤ 3 := by omega
      exact_mod_cast this
    have hid : 2 * Real.pi * (t : ℝ) / 7 = 2 * Real.pi - 2 * Real.pi * (u : ℝ) / 7 := by
      have htu : (t : ℝ) + (u : ℝ) = 7 := by exact_mod_cast hut
      nlinarith [Real.pi_pos]
    rw [hid, Real.cos_two_pi_sub]
    have hle : 2 * Real.pi * (u : ℝ) / 7 ≤ 6 * Real.pi / 7 := by nlinarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hle

/-! ### The diameter of the eroded heptagon -/

/-- The normals at `6 pi / 7` and `8 pi / 7` have the same cosine, opposite sines. -/
lemma cos_six_cos_eight :
    Real.cos (6 * Real.pi / 7) = Real.cos (8 * Real.pi / 7) := by
  rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, Real.cos_two_pi_sub]

/-- The five one-sided constraints at `0`, `3` and `4` already force `0 <= rho`. -/
lemma rho_nonneg {rho : ℝ} {x : ℝ²} (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho) : 0 ≤ rho := by
  have h0 : x 0 ≤ rho := by
    have := hx 0
    simpa [dot, Nvec, Nz, dir, pt] using this
  have h3 : Real.cos (2 * Real.pi * 3 / 7) * x 0 + Real.sin (2 * Real.pi * 3 / 7) * x 1 ≤ rho := by
    have := hx 3
    simpa [dot, Nvec, Nz, dir, pt] using this
  have h4 : Real.cos (2 * Real.pi * 4 / 7) * x 0 + Real.sin (2 * Real.pi * 4 / 7) * x 1 ≤ rho := by
    have := hx 4
    simpa [dot, Nvec, Nz, dir, pt] using this
  rw [show 2 * Real.pi * 3 / 7 = 6 * Real.pi / 7 by ring] at h3
  rw [show 2 * Real.pi * 4 / 7 = 8 * Real.pi / 7 by ring] at h4
  rw [← cos_six_cos_eight] at h4
  have hs : Real.sin (8 * Real.pi / 7) = -Real.sin (6 * Real.pi / 7) := by
    rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, Real.sin_two_pi_sub]
  rw [hs] at h4
  have hc : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := cos_six_pi_div_seven_neg
  rw [hc] at h3 h4
  have hk := cos7_pos
  nlinarith [h0, h3, h4]

/-- Seven unit vectors at the heptagon's angles, two of which are at most the longest diagonal
apart. -/
lemma V_dist (p q : Fin 7) : ‖Vvec p - Vvec q‖ ≤ 2 * Real.sin (3 * Real.pi / 7) := by
  have key : ∀ a b : Fin 7, (b : ℕ) ≤ (a : ℕ) →
      ‖Vvec a - Vvec b‖ ≤ 2 * Real.sin (3 * Real.pi / 7) := by
    intro a b hab
    rw [Vvec_angle a, Vvec_angle b]
    refine dir_dist _ _ ?_
    have hsub : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) = (((a : ℕ) - (b : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab]
    have hle6 : (a : ℕ) - (b : ℕ) ≤ 6 := by
      have := a.isLt
      omega
    rw [show 2 * Real.pi * ((a : ℕ) : ℝ) / 7 + Real.pi / 7
        - (2 * Real.pi * ((b : ℕ) : ℝ) / 7 + Real.pi / 7)
        = 2 * Real.pi * (((a : ℕ) - (b : ℕ) : ℕ) : ℝ) / 7 by rw [← hsub]; ring]
    exact cos_seven_step _ hle6
  by_cases h : (q : ℕ) ≤ (p : ℕ)
  · exact key p q h
  · rw [norm_sub_rev]
    exact key q p (by omega)

/-- **Two centres in the eroded heptagon are at most the diagonal apart.** -/
theorem hep_diameter {rho : ℝ} {x y : ℝ²}
    (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho)
    (hy : ∀ i : Fin 7, dot (Nvec i) y ≤ rho)
    (hsep : 2 ≤ dist x y) :
    2 * Real.cos (Real.pi / 7) ≤ 2 * Real.sin (3 * Real.pi / 7) * rho := by
  have hd : 0 < dist x y := by linarith
  have hrho : 0 ≤ rho := rho_nonneg hx
  set w : ℝ² := y - x with hw
  have hwnorm : ‖w‖ = dist x y := by
    rw [hw, dist_eq_norm]
    exact norm_sub_rev y x
  set u : ℝ² := (dist x y)⁻¹ • w with hudef
  have hu : dot u u = 1 := by
    have h : ‖u‖ = 1 := by
      rw [hudef, norm_smul, hwnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
        inv_mul_cancel₀ (ne_of_gt hd)]
    rw [dot_self_eq, h]
    norm_num
  have hune : dot (-u) (-u) = 1 := by
    rw [dot_neg_left, dot_neg_right, hu]
    ring
  obtain ⟨j1, -, hb1⟩ := hep_width (rho := rho) (u := u) (x := y) hu hy
  obtain ⟨j2, -, hb2⟩ := hep_width (rho := rho) (u := -u) (x := x) hune hx
  have hb2' : Real.cos (Real.pi / 7) * (-dot u x) ≤ rho * (-dot u (Vvec j2)) := by
    have h1 : dot (-u) x = -dot u x := dot_neg_left u x
    have h2 : dot (-u) (Vvec j2) = -dot u (Vvec j2) := dot_neg_left u (Vvec j2)
    rwa [h1, h2] at hb2
  have hcomb : Real.cos (Real.pi / 7) * dot u (y - x)
      ≤ rho * (dot u (Vvec j1) - dot u (Vvec j2)) := by
    have h3 : dot u (y - x) = dot u y - dot u x := dot_sub_right u y x
    rw [h3]
    have e1 : Real.cos (Real.pi / 7) * (dot u y - dot u x)
        = Real.cos (Real.pi / 7) * dot u y + Real.cos (Real.pi / 7) * (-dot u x) := by ring
    rw [e1]
    have e2 : rho * (dot u (Vvec j1) - dot u (Vvec j2))
        = rho * dot u (Vvec j1) + rho * (-dot u (Vvec j2)) := by ring
    rw [e2]
    linarith
  have hspread : dot u (Vvec j1) - dot u (Vvec j2) ≤ 2 * Real.sin (3 * Real.pi / 7) := by
    have h1 : dot u (Vvec j1) - dot u (Vvec j2) = dot u (Vvec j1 - Vvec j2) := by
      rw [dot_sub_right]
    rw [h1]
    have h2 := dot_le_dist hu (v := Vvec j1 - Vvec j2)
    have hV := V_dist j1 j2
    linarith [h2, hV]
  have hdisteq : dot u (y - x) = dist x y := by
    have h3 : dot u (y - x) = dot u w := by rw [hw]
    rw [h3, hudef, dot_smul_left, dot_self_eq, hwnorm]
    field_simp
  have hk : (0 : ℝ) < Real.cos (Real.pi / 7) := cos7_pos
  have hmul : Real.cos (Real.pi / 7) * dot u (y - x)
      ≤ rho * (2 * Real.sin (3 * Real.pi / 7)) := by
    have h5 := mul_le_mul_of_nonneg_left hspread hrho
    linarith
  rw [hdisteq] at hmul
  have h2 : Real.cos (Real.pi / 7) * 2 ≤ Real.cos (Real.pi / 7) * dist x y :=
    mul_le_mul_of_nonneg_left hsep hk.le
  nlinarith [hmul, h2]

/-! ### The erosion of the heptagon -/

lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show dist (φ p) (φ 0) < 1
    rw [φ.dist_eq, dist_eq_norm, sub_zero]
    have h := hp
    simp only [Circle, Set.mem_setOf_eq, one_pow] at h
    nlinarith [norm_sq_eq_coords p, norm_nonneg p,
      (by norm_num : ((1 : ℝ≥0) : ℝ) ^ 2 = 1)]
  · intro h
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    have h1sq : ((1 : ℝ≥0) : ℝ) ^ 2 = 1 := by norm_num
    have hd : ‖φ.symm q‖ = dist q (φ 0) := by
      have h1 : ‖φ.symm q‖ = dist (φ.symm q) 0 := by rw [dist_eq_norm]; simp
      have h2 : dist (φ.symm q) 0 = dist q (φ 0) := by
        have := (φ.symm).dist_eq (x := q) (y := φ 0)
        rwa [IsometryEquiv.symm_apply_apply] at this
      rw [h1, h2]
    have hs : ‖φ.symm q‖ ^ 2 = (φ.symm q) 0 ^ 2 + (φ.symm q) 1 ^ 2 := norm_sq_eq_coords _
    have h' : dist q (φ 0) < 1 := h
    show (φ.symm q) 0 ^ 2 + (φ.symm q) 1 ^ 2 < ((1 : ℝ≥0) : ℝ) ^ 2
    nlinarith [hd, hs, h', h1sq, norm_nonneg (φ.symm q)]

lemma disjoint_unit_disks {x y : ℝ²} (h : 2 ≤ dist x y) :
    Disjoint {q : ℝ² | dist q x < 1} {q : ℝ² | dist q y < 1} := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  simp only [Set.mem_ofPred_eq] at hq1 hq2
  rw [dist_comm q x] at hq1
  linarith [dist_triangle x q y, hq1, hq2]

lemma centres_apart {φ ψ : ℝ² ≃ᵢ ℝ²}
    (h : Disjoint (φ '' Circle 1) (ψ '' Circle 1)) : 2 ≤ dist (φ 0) (ψ 0) := by
  by_contra hc
  push Not at hc
  rw [image_circle_one, image_circle_one] at h
  rw [dist_eq_norm] at hc
  set m : ℝ² := (1 / 2 : ℝ) • (φ 0 + ψ 0) with hm
  have hφ : ‖(1 / 2 : ℝ) • (ψ 0 - φ 0)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2), norm_sub_rev]
    linarith
  have hψ : ‖(1 / 2 : ℝ) • (φ 0 - ψ 0)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  have h1 : m ∈ {q : ℝ² | dist q (φ 0) < 1} := by
    show dist m (φ 0) < 1
    rw [dist_eq_norm, show m - φ 0 = (1 / 2 : ℝ) • (ψ 0 - φ 0) by rw [hm]; module]
    exact hφ
  have h2 : m ∈ {q : ℝ² | dist q (ψ 0) < 1} := by
    show dist m (ψ 0) < 1
    rw [dist_eq_norm, show m - ψ 0 = (1 / 2 : ℝ) • (φ 0 - ψ 0) by rw [hm]; module]
    exact hψ
  have hmem : m ∈ {q : ℝ² | dist q (φ 0) < 1} ∩ {q : ℝ² | dist q (ψ 0) < 1} := ⟨h1, h2⟩
  rw [Set.disjoint_iff_inter_eq_empty] at h
  rw [h] at hmem
  exact hmem

/-- A centre one inside every side of the heptagon. -/
lemma hep_erode {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 7 s) (i : Fin 7) :
    dot (Nvec i) c + 1 ≤ s / (2 * Real.tan (Real.pi / 7)) := by
  set co := Real.cos (2 * Real.pi * ((i : ℕ) : ℝ) / 7) with hco
  set si := Real.sin (2 * Real.pi * ((i : ℕ) : ℝ) / 7) with hsi
  have hunit : co ^ 2 + si ^ 2 = 1 := by
    rw [hco, hsi]
    exact Real.cos_sq_add_sin_sq _
  have hdotc : dot (Nvec i) c = c 0 * co + c 1 * si := by
    rw [hco, hsi]
    simp only [dot, Nvec, Nz, dir, pt_zero, pt_one]
    push_cast
    ring
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * co + c 1 * si + t ≤ s / (2 * Real.tan (Real.pi / 7)) := by
    intro t ht0 ht1
    have hmem : pt (c 0 + t * co) (c 1 + t * si) ∈ (IsometryEquiv.addRight c) '' Circle 1 := by
      rw [image_circle_one]
      simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add]
      have hsq : dist (pt (c 0 + t * co) (c 1 + t * si)) c ^ 2 = t ^ 2 := by
        rw [dist_sq_eq]
        simp
        nlinarith [hunit]
      have hnn : 0 ≤ dist (pt (c 0 + t * co) (c 1 + t * si)) c := dist_nonneg
      have heq : dist (pt (c 0 + t * co) (c 1 + t * si)) c = t := by
        have h1 : dist (pt (c 0 + t * co) (c 1 + t * si)) c
            = Real.sqrt (dist (pt (c 0 + t * co) (c 1 + t * si)) c ^ 2) :=
          (Real.sqrt_sq hnn).symm
        rw [h1, hsq, Real.sqrt_sq ht0]
      rw [heq]
      exact ht1
    have hh := h hmem i
    simp only [RegularPolygon, Set.mem_ofPred_eq] at hh
    simp only [pt_zero, pt_one] at hh
    nlinarith [hunit, hh]
  have key2 : ∀ eps : ℝ, 0 < eps →
      c 0 * co + c 1 * si + 1 ≤ s / (2 * Real.tan (Real.pi / 7)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  have hfin := le_of_forall_pos_le_add key2
  rw [hdotc]
  exact hfin

/-- A point one inside every side of the heptagon carries its unit disk into it. -/
lemma dotNvec (q : ℝ²) (i : Fin 7) :
    dot (Nvec i) q
      = q 0 * Real.cos (2 * Real.pi * (i : ℝ) / ((7 : ℕ) : ℝ))
        + q 1 * Real.sin (2 * Real.pi * (i : ℝ) / ((7 : ℕ) : ℝ)) := by
  simp only [dot, Nvec, Nz, dir, pt_zero, pt_one]
  push_cast
  ring

lemma disk_in_hep {s : ℝ} {c : ℝ²}
    (h : ∀ i : Fin 7, dot (Nvec i) c + 1 ≤ s / (2 * Real.tan (Real.pi / 7))) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ RegularPolygon 7 s := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  intro i
  rw [← dotNvec q i]
  have h1 : dot (Nvec i) (q - c) ≤ dist q c := by
    have h2 := dot_le_norm_mul (Nvec i) (q - c)
    have h3 : ‖Nvec i‖ = 1 := by
      have h4 := dot_self_eq (Nvec i)
      rw [Nself i] at h4
      nlinarith [norm_nonneg (Nvec i)]
    rw [h3, one_mul, ← dist_eq_norm] at h2
    exact h2
  have hsplit : dot (Nvec i) q = dot (Nvec i) c + dot (Nvec i) (q - c) := by
    conv_lhs => rw [show q = c + (q - c) from by abel]
    rw [dot_add_right]
  rw [hsplit]
  linarith [h i, h1, hq]

/-! ### The closing algebra -/

lemma tan7_pos : (0 : ℝ) < Real.tan (Real.pi / 7) := by
  apply Real.tan_pos_of_pos_of_lt_pi_div_two
  · exact div_pos Real.pi_pos (by norm_num)
  · nlinarith [Real.pi_pos]

lemma sin3_pin :
    Real.sin (3 * Real.pi / 7) = 3 * Real.sin (Real.pi / 7) - 4 * Real.sin (Real.pi / 7) ^ 3 := by
  have h := Real.sin_three_mul (Real.pi / 7)
  rw [show 3 * (Real.pi / 7) = 3 * Real.pi / 7 by ring] at h
  exact h

lemma sin3_pos : (0 : ℝ) < Real.sin (3 * Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The record's closed form is the generic two-centre value `2 tan (pi / 7) (1 + cos (pi / 7) /
sin (3 pi / 7))`; the difference is a multiple of the pinned cubic. -/
lemma closing :
    ((-2) - 4 * Real.cos (Real.pi / 7) + 8 * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7)
        + 8 * Real.sin (Real.pi / 7) + 8 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)
        - 16 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7))
      = 2 * Real.tan (Real.pi / 7)
        * (1 + Real.cos (Real.pi / 7) / Real.sin (3 * Real.pi / 7)) := by
  set c := Real.cos (Real.pi / 7) with hc
  set s := Real.sin (Real.pi / 7) with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact Real.cos_sq_add_sin_sq _
  have hcub : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 := by rw [hc]; exact cos7_cubic
  have hc0 : c ≠ 0 := by rw [hc]; exact ne_of_gt cos7_pos
  have hs0 : s ≠ 0 := by rw [hs]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos]))
  -- `sin (3 pi / 7) = s * (4 c ^ 2 - 1)` is the half-angle pin in disguise
  have hs3' : Real.sin (3 * Real.pi / 7) = s * (4 * c ^ 2 - 1) := by
    have hstep : s * (c ^ 2 + s ^ 2) = s := by rw [hcs]; ring
    rw [sin3_pin, ← hs]
    nlinarith [hstep]
  have h4 : 4 * c ^ 2 - 1 ≠ 0 := by
    intro h
    have hzero : s * (4 * c ^ 2 - 1) = 0 := by rw [h]; ring
    rw [← hs3'] at hzero
    linarith [sin3_pos]
  -- the cleared identity: a multiple of the pinned cubic
  have hkey : c * (4 * c ^ 2 - 1)
        * ((-2) - 4 * c + 8 * c * c + 8 * s + 8 * s * c - 16 * s * c * c)
      = 2 * s * (4 * c ^ 2 - 1) + 2 * c := by
    have h : c * (4 * c ^ 2 - 1)
          * ((-2) - 4 * c + 8 * c * c + 8 * s + 8 * s * c - 16 * s * c * c)
        - (2 * s * (4 * c ^ 2 - 1) + 2 * c)
        = (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) * (-8 * c ^ 2 * s + 4 * c ^ 2 + 2 * s) := by
      ring
    rw [hcub] at h
    linarith
  have hE : (-2) - 4 * c + 8 * c * c + 8 * s + 8 * s * c - 16 * s * c * c
      = (2 * s * (4 * c ^ 2 - 1) + 2 * c) / (c * (4 * c ^ 2 - 1)) := by
    rw [eq_div_iff (mul_ne_zero hc0 h4)]
    linarith [hkey]
  rw [hs3', Real.tan_eq_sin_div_cos, ← hc, ← hs, hE]
  field_simp

/-! ### The arrangement -/

/-- The circumradius of the eroded heptagon: the two centres sit at opposite ends of its longest
diagonal. -/
noncomputable def R7 : ℝ := 1 / Real.sin (3 * Real.pi / 7)

lemma R7_pos : (0 : ℝ) < R7 := by
  rw [R7]
  exact one_div_pos.mpr sin3_pos

lemma R7_sin3 : R7 * Real.sin (3 * Real.pi / 7) = 1 := by
  rw [R7, one_div, inv_mul_cancel₀ (ne_of_gt sin3_pos)]

/-- The five odd multiples of `pi / 7` up to `11 pi / 7`, and `-pi / 7`, have cosine at most
`cos (pi / 7)`. -/
lemma cos_odd_pi_div_seven (m : ℝ)
    (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = -1) :
    Real.cos (m * Real.pi / 7) ≤ Real.cos (Real.pi / 7) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · rw [show (9 : ℝ) * Real.pi / 7 = 2 * Real.pi - 5 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · rw [show (11 : ℝ) * Real.pi / 7 = 2 * Real.pi - 3 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · rw [show (-1 : ℝ) * Real.pi / 7 = -(Real.pi / 7) by ring, Real.cos_neg]

/-- A corner of the eroded heptagon: the cosine of the angle to the normal direction is at most
`cos (pi / 7)`. -/
lemma corner_cos (i : Fin 7) :
    Real.cos (2 * Real.pi * (i : ℝ) / 7 - Real.pi / 7) ≤ Real.cos (Real.pi / 7) := by
  have hm : 2 * (i : ℝ) - 1 = 1 ∨ 2 * (i : ℝ) - 1 = 3 ∨ 2 * (i : ℝ) - 1 = 5
      ∨ 2 * (i : ℝ) - 1 = 7 ∨ 2 * (i : ℝ) - 1 = 9 ∨ 2 * (i : ℝ) - 1 = 11
      ∨ 2 * (i : ℝ) - 1 = -1 := by
    fin_cases i <;> norm_num
  have h := cos_odd_pi_div_seven (2 * (i : ℝ) - 1) hm
  rwa [show (2 * (i : ℝ) - 1) * Real.pi / 7 = 2 * Real.pi * (i : ℝ) / 7 - Real.pi / 7 by ring]
    at h

/-- The first centre, at the corner between the sides `0` and `1`. -/
noncomputable def cen0 : ℝ² :=
  pt (R7 * Real.cos (Real.pi / 7)) (R7 * Real.sin (Real.pi / 7))

/-- The second centre, at the vertex opposite the side `3`. -/
noncomputable def cen1 : ℝ² := pt (-R7) 0

/-- The two centres at the ends of the longest diagonal of the eroded heptagon. -/
noncomputable def cen : Fin 2 → ℝ² := ![cen0, cen1]

lemma cen_zero : cen 0 = cen0 := rfl
lemma cen_one : cen 1 = cen1 := rfl

lemma cen0_in : ∀ i : Fin 7, dot (Nvec i) cen0 ≤ R7 * Real.cos (Real.pi / 7) := by
  intro i
  have hle : Real.cos (2 * Real.pi * (i : ℝ) / 7 - Real.pi / 7) ≤ Real.cos (Real.pi / 7) :=
    corner_cos i
  have hcos : Real.cos (2 * Real.pi * (i : ℝ) / 7) * Real.cos (Real.pi / 7)
      + Real.sin (2 * Real.pi * (i : ℝ) / 7) * Real.sin (Real.pi / 7)
      = Real.cos (2 * Real.pi * (i : ℝ) / 7 - Real.pi / 7) := (Real.cos_sub _ _).symm
  rw [dotNvec, cen0]
  simp only [pt_zero, pt_one]
  calc (R7 * Real.cos (Real.pi / 7)) * Real.cos (2 * Real.pi * (i : ℝ) / 7)
        + (R7 * Real.sin (Real.pi / 7)) * Real.sin (2 * Real.pi * (i : ℝ) / 7)
      = R7 * (Real.cos (2 * Real.pi * (i : ℝ) / 7) * Real.cos (Real.pi / 7)
          + Real.sin (2 * Real.pi * (i : ℝ) / 7) * Real.sin (Real.pi / 7)) := by ring
    _ = R7 * Real.cos (2 * Real.pi * (i : ℝ) / 7 - Real.pi / 7) := by rw [hcos]
    _ ≤ R7 * Real.cos (Real.pi / 7) := mul_le_mul_of_nonneg_left hle R7_pos.le

lemma cen1_in : ∀ i : Fin 7, dot (Nvec i) cen1 ≤ R7 * Real.cos (Real.pi / 7) := by
  intro i
  have hstep : Real.cos (6 * Real.pi / 7) ≤ Real.cos (2 * Real.pi * (i : ℝ) / 7) :=
    cos_seven_step (i : ℕ) (by omega)
  have hneg : -Real.cos (2 * Real.pi * (i : ℝ) / 7) ≤ Real.cos (Real.pi / 7) := by
    have h := cos_six_pi_div_seven_neg
    linarith
  rw [dotNvec, cen1]
  simp only [pt_zero, pt_one]
  calc (-R7) * Real.cos (2 * Real.pi * (i : ℝ) / 7)
        + 0 * Real.sin (2 * Real.pi * (i : ℝ) / 7)
      = R7 * (-Real.cos (2 * Real.pi * (i : ℝ) / 7)) := by ring
    _ ≤ R7 * Real.cos (Real.pi / 7) := mul_le_mul_of_nonneg_left hneg R7_pos.le

lemma sin3_sq : Real.sin (3 * Real.pi / 7) ^ 2 = (1 + Real.cos (Real.pi / 7)) / 2 := by
  have h2 : Real.cos (2 * (3 * Real.pi / 7))
      = Real.cos (3 * Real.pi / 7) ^ 2 - Real.sin (3 * Real.pi / 7) ^ 2 := Real.cos_two_mul' _
  have hs := Real.cos_sq_add_sin_sq (3 * Real.pi / 7)
  have h6 : Real.cos (2 * (3 * Real.pi / 7)) = -Real.cos (Real.pi / 7) := by
    rw [show 2 * (3 * Real.pi / 7) = 6 * Real.pi / 7 by ring, cos_six_pi_div_seven_neg]
  linarith [h2, hs, h6]

lemma cen_dist : dist cen0 cen1 = 2 := by
  have hsq : dist cen0 cen1 ^ 2 = 4 := by
    have hd : dist cen0 cen1 ^ 2 = R7 ^ 2 * (2 + 2 * Real.cos (Real.pi / 7)) := by
      rw [dist_sq_eq]
      simp only [cen0, cen1, pt_zero, pt_one, PiLp.sub_apply]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi / 7)
      nlinarith
    have hR : R7 ^ 2 * Real.sin (3 * Real.pi / 7) ^ 2 = 1 := by
      have h := R7_sin3
      nlinarith
    nlinarith [hd, hR, sin3_sq]
  have hnn : (0 : ℝ) ≤ dist cen0 cen1 := dist_nonneg
  nlinarith [hsq, hnn, sq_nonneg (dist cen0 cen1 - 2)]

/-! ### The lower bound -/

theorem cirinhep_2_lower :
    ((-2) - 4 * Real.cos (Real.pi / 7) + 8 * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7)
        + 8 * Real.sin (Real.pi / 7) + 8 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)
        - 16 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7))
      ∈ lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 7 s))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  have key0 : (IsometryEquiv.addRight (P.embeddings 0 0)) '' Circle 1 ⊆ RegularPolygon 7 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 0
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have key1 : (IsometryEquiv.addRight (P.embeddings 1 0)) '' Circle 1 ⊆ RegularPolygon 7 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 1
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have h0 : ∀ i : Fin 7, dot (Nvec i) (P.embeddings 0 0)
      ≤ s / (2 * Real.tan (Real.pi / 7)) - 1 := by
    intro i
    have := hep_erode key0 i
    linarith
  have h1 : ∀ i : Fin 7, dot (Nvec i) (P.embeddings 1 0)
      ≤ s / (2 * Real.tan (Real.pi / 7)) - 1 := by
    intro i
    have := hep_erode key1 i
    linarith
  have hsep : 2 ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) :=
    centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
  have hdiam := hep_diameter h0 h1 hsep
  have hsigma := sin3_pos
  have hrho : Real.cos (Real.pi / 7) / Real.sin (3 * Real.pi / 7)
      ≤ s / (2 * Real.tan (Real.pi / 7)) - 1 := by
    rw [div_le_iff₀ hsigma]
    nlinarith [hdiam]
  have hspos : (0 : ℝ) < 2 * Real.tan (Real.pi / 7) := by linarith [tan7_pos]
  have hmul := mul_le_mul_of_nonneg_left hrho hspos.le
  have ht0 : Real.tan (Real.pi / 7) ≠ 0 := ne_of_gt tan7_pos
  have hst : 2 * Real.tan (Real.pi / 7) * (s / (2 * Real.tan (Real.pi / 7)) - 1)
      = s - 2 * Real.tan (Real.pi / 7) := by
    field_simp
  rw [hst] at hmul
  rw [closing]
  nlinarith [hmul]

theorem cirinhep_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 7 s))} ((-2) - 4 * (Real.cos (Real.pi / 7)) + 8 * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7)) + 8 * (Real.sin (Real.pi / 7)) + 8 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) - 16 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) := by
  set E : ℝ := ((-2) - 4 * Real.cos (Real.pi / 7) + 8 * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7)
        + 8 * Real.sin (Real.pi / 7) + 8 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)
        - 16 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7)) with hE
  have hVrho : E = 2 * Real.tan (Real.pi / 7) * (1 + R7 * Real.cos (Real.pi / 7)) := by
    rw [hE, closing]
    congr 1
    rw [R7]
    field_simp
  have hsep2 : (2 : ℝ) ≤ dist (cen 0) (cen 1) := by
    rw [cen_zero, cen_one]
    linarith [cen_dist]
  constructor
  · refine ⟨⟨fun i => IsometryEquiv.addRight (cen i), ?_, ?_⟩⟩
    · intro i j hij
      rw [image_circle_one, image_circle_one]
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | simpa using disjoint_unit_disks hsep2
          | simpa using (disjoint_unit_disks hsep2).symm
    · intro i
      refine disk_in_hep ?_
      intro k'
      have hc : E / (2 * Real.tan (Real.pi / 7)) = 1 + R7 * Real.cos (Real.pi / 7) := by
        rw [hVrho]
        have ht : Real.tan (Real.pi / 7) ≠ 0 := ne_of_gt tan7_pos
        field_simp
      rw [hc]
      fin_cases i
      · change dot (Nvec k') cen0 + 1 ≤ 1 + R7 * Real.cos (Real.pi / 7)
        have := cen0_in k'
        linarith
      · change dot (Nvec k') cen1 + 1 ≤ 1 + R7 * Real.cos (Real.pi / 7)
        have := cen1_in k'
        linarith
  · rw [hE]
    exact cirinhep_2_lower

end

end SquarePacking
