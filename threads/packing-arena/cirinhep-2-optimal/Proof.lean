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
/-
# cirinhep/2 — work in progress

`cos (pi / 7)` is pinned twice (a decimal box `0.89 < cos (pi / 7) < 0.91` and the cubic
`8 x ^ 3 - 4 x ^ 2 - 4 x + 1`, from Chebyshev's `T 7`), the seven normals and vertex directions are
defined, and the one hard lemma `hep_width` is stated. That lemma is the only `sorry` of our own;
the challenge's own statement of `cirinhep_2_optimal`, below, still carries the challenge's `sorry`.
Nothing here is verified, and nothing was sent to the arena.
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

/-! ### The seven normals and the seven vertex directions -/

/-- The outward unit normal of side `i` of the heptagon inscribed in the unit circle. -/
def Nvec (i : Fin 7) : ℝ² :=
  pt (Real.cos (2 * Real.pi * i / 7)) (Real.sin (2 * Real.pi * i / 7))

/-- The vertex direction between the sides `i` and `i + 1`; its length is `2 cos (pi / 7)`. -/
def Vvec (i : Fin 7) : ℝ² := Nvec i + Nvec (i + 1)

@[simp] lemma Nvec_zero : Nvec 0 = pt 1 0 := by
  simp [Nvec]

/-! ### The one hard lemma

Everything the lower bound needs is this: the support function of the eroded heptagon, divided by the
support function of the heptagon's own vertex set, is at most `rho / cos (pi / 7)`. It is the
`k = 7` case of the support-function lemma that proved `cirinpen/2` for `k = 5`, and it splits into
the same three parts:

1. a maximum of `u · Vvec` at some index `j`, hence (by the recursion
   `Nvec (j + 2) = 2 cos (2 pi / 7) • Nvec (j + 1) - Nvec j`, which is the product-to-sum identity)
   `0 <= X - c Y` and `0 <= Y - c X` for `X = u · Nvec j`, `Y = u · Nvec (j + 1)`,
   `c = cos (2 pi / 7)`;
2. the cone decomposition `u = a • Nvec j + b • Nvec (j + 1)` with `a, b >= 0`, from the two
   inequalities and `1 - c ^ 2 > 0`;
3. multiply the seven constraints by `a` and `b` and add, and read the result as
   `cos (pi / 7) * u · x <= rho * u · Vvec j` through
   `Nvec j + Nvec (j + 1) = 2 cos (pi / 7) • Vvec j`, which is the half-angle pin.

Step 1 needs the recursion for the seven indices, which is seven applications of
`Real.cos_add_cos`; steps 2 and 3 are the `nlinarith` block of the pentagon proof with
`cos (2 pi / 7)` in place of `(sqrt 5 - 1) / 4`. This is the statement that is open here. -/
theorem hep_width {rho : ℝ} {u x : ℝ²} (hu : dot u u = 1)
    (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho) :
    ∃ j : Fin 7, (∀ i : Fin 7, dot u (Vvec i) ≤ dot u (Vvec j)) ∧
      Real.cos (Real.pi / 7) * dot u x ≤ rho * dot u (Vvec j) := by
  sorry

end
theorem cirinhep_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 7 s))} ((-2) - 4 * (Real.cos (Real.pi / 7)) + 8 * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7)) + 8 * (Real.sin (Real.pi / 7)) + 8 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) - 16 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) := by
  sorry

end SquarePacking
