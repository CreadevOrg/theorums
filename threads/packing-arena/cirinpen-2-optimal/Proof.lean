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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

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


set_option maxHeartbeats 1000000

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

/-! ### The trigonometric values of the pentagon -/

lemma sq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma pos5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)

lemma pcos36 : Real.cos (Real.pi / 5) = (1 + √5) / 4 := Real.cos_pi_div_five

lemma psin36 : Real.sin (Real.pi / 5) = √(10 - 2 * √5) / 4 := by
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsq : (4 * Real.sin (Real.pi / 5)) ^ 2 = 10 - 2 * √5 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [Real.cos_pi_div_five] at h
    nlinarith [h, sq5]
  have h4 : 4 * Real.sin (Real.pi / 5) = √(10 - 2 * √5) := by
    rw [← hsq, Real.sqrt_sq (by linarith)]
  linarith [h4]

lemma pcos72 : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by
  have h : Real.cos (2 * Real.pi / 5) = Real.cos (2 * (Real.pi / 5)) := by ring_nf
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sq5]

lemma psin72 : Real.sin (2 * Real.pi / 5) = √(10 + 2 * √5) / 4 := by
  have hpos : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsq : (4 * Real.sin (2 * Real.pi / 5)) ^ 2 = 10 + 2 * √5 := by
    have h : Real.sin (2 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
      rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
    rw [h, psin36, Real.cos_pi_div_five]
    rw [show (4 * (2 * (√(10 - 2 * √5) / 4) * ((1 + √5) / 4))) ^ 2
        = (√(10 - 2 * √5)) ^ 2 * (1 + √5) ^ 2 / 4 by ring]
    rw [Real.sq_sqrt (by nlinarith [sq5, pos5])]
    nlinarith [sq5]
  have h4 : 4 * Real.sin (2 * Real.pi / 5) = √(10 + 2 * √5) := by
    rw [← hsq, Real.sqrt_sq (by linarith [hpos])]
  linarith [h4]

lemma pc144 : Real.cos (4 * Real.pi / 5) = -((1 + √5) / 4) := by
  rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, pcos36]

lemma ps144 : Real.sin (4 * Real.pi / 5) = √(10 - 2 * √5) / 4 := by
  rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub, psin36]

lemma pc216 : Real.cos (6 * Real.pi / 5) = -((1 + √5) / 4) := by
  rw [show (6 : ℝ) * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi, pcos36]

lemma ps216 : Real.sin (6 * Real.pi / 5) = -(√(10 - 2 * √5) / 4) := by
  rw [show (6 : ℝ) * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi, psin36]

lemma pc288 : Real.cos (8 * Real.pi / 5) = (√5 - 1) / 4 := by
  rw [show (8 : ℝ) * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
    Real.cos_two_pi_sub, pcos72]

lemma ps288 : Real.sin (8 * Real.pi / 5) = -(√(10 + 2 * √5) / 4) := by
  rw [show (8 : ℝ) * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
    Real.sin_two_pi_sub, psin72]

lemma pc108 : Real.cos (3 * Real.pi / 5) = -((√5 - 1) / 4) := by
  rw [show (3 : ℝ) * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub, pcos72]

lemma ps108 : Real.sin (3 * Real.pi / 5) = √(10 + 2 * √5) / 4 := by
  rw [show (3 : ℝ) * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub, psin72]

lemma pc252 : Real.cos (7 * Real.pi / 5) = -((√5 - 1) / 4) := by
  rw [show (7 : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 + Real.pi by ring, Real.cos_add_pi, pcos72]

lemma ps252 : Real.sin (7 * Real.pi / 5) = -(√(10 + 2 * √5) / 4) := by
  rw [show (7 : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 + Real.pi by ring, Real.sin_add_pi, psin72]

lemma pc324 : Real.cos (9 * Real.pi / 5) = (1 + √5) / 4 := by
  rw [show (9 : ℝ) * Real.pi / 5 = 2 * Real.pi - Real.pi / 5 by ring, Real.cos_two_pi_sub, pcos36]

lemma ps324 : Real.sin (9 * Real.pi / 5) = -(√(10 - 2 * √5) / 4) := by
  rw [show (9 : ℝ) * Real.pi / 5 = 2 * Real.pi - Real.pi / 5 by ring, Real.sin_two_pi_sub, psin36]

/-! ### Radical identities -/

lemma sqA : (√(10 - 2 * √5) : ℝ) ^ 2 = 10 - 2 * √5 :=
  Real.sq_sqrt (by nlinarith [sq5])

lemma sqC : (√(10 + 2 * √5) : ℝ) ^ 2 = 10 + 2 * √5 :=
  Real.sq_sqrt (by nlinarith [sq5])

lemma mul_AC : √(10 - 2 * √5) * √(10 + 2 * √5) = 4 * √5 := by
  rw [← Real.sqrt_mul (by nlinarith [sq5])]
  have h : (10 - 2 * √5) * (10 + 2 * √5) = 80 := by nlinarith [sq5]
  rw [h, show (80 : ℝ) = 16 * 5 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
  norm_num

lemma sqb : (√(5 - 2 * √5) : ℝ) ^ 2 = 5 - 2 * √5 :=
  Real.sq_sqrt (by nlinarith [sq5])

lemma mul_b : √(5 - 2 * √5) * (1 + √5) = √(10 - 2 * √5) := by
  have h1 : √((1 + √5) ^ 2) = 1 + √5 := Real.sqrt_sq (by nlinarith [pos5])
  rw [← h1, ← Real.sqrt_mul (by nlinarith [sq5])]
  congr 1
  nlinarith [sq5]

/-! ### The outward normals and the vertices of the pentagon -/

/-- The outward unit normal of the `i`-th side. -/
def Nvec (i : Fin 5) : ℝ² :=
  pt (Real.cos (2 * Real.pi * i / 5)) (Real.sin (2 * Real.pi * i / 5))

/-- The directions of the vertices. -/
def Vvec (i : Fin 5) : ℝ² :=
  pt (Real.cos (Real.pi * (2 * i + 1) / 5)) (Real.sin (Real.pi * (2 * i + 1) / 5))

lemma Nvec_zero : Nvec 0 = pt 1 0 := by
  have h0 : 2 * Real.pi * ((0 : Fin 5) : ℝ) / 5 = 0 := by norm_num; try ring_nf
  rw [Nvec, pt_eq_iff, h0, Real.cos_zero, Real.sin_zero]
  exact ⟨rfl, rfl⟩

lemma Nvec_one : Nvec 1 = pt ((√5 - 1) / 4) (√(10 + 2 * √5) / 4) := by
  have h0 : 2 * Real.pi * ((1 : Fin 5) : ℝ) / 5 = 2 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Nvec, pt_eq_iff, h0, pcos72, psin72]
  exact ⟨rfl, rfl⟩

lemma Nvec_two : Nvec 2 = pt (-((1 + √5) / 4)) (√(10 - 2 * √5) / 4) := by
  have h0 : 2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 = 4 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Nvec, pt_eq_iff, h0, pc144, ps144]
  exact ⟨rfl, rfl⟩

lemma Nvec_three : Nvec 3 = pt (-((1 + √5) / 4)) (-(√(10 - 2 * √5) / 4)) := by
  have h0 : 2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 = 6 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Nvec, pt_eq_iff, h0, pc216, ps216]
  exact ⟨rfl, rfl⟩

lemma Nvec_four : Nvec 4 = pt ((√5 - 1) / 4) (-(√(10 + 2 * √5) / 4)) := by
  have h0 : 2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 = 8 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Nvec, pt_eq_iff, h0, pc288, ps288]
  exact ⟨rfl, rfl⟩

lemma Vvec_zero : Vvec 0 = pt ((1 + √5) / 4) (√(10 - 2 * √5) / 4) := by
  have h0 : Real.pi * (2 * ((0 : Fin 5) : ℝ) + 1) / 5 = Real.pi / 5 := by norm_num; try ring_nf
  rw [Vvec, pt_eq_iff, h0, pcos36, psin36]
  exact ⟨rfl, rfl⟩

lemma Vvec_one : Vvec 1 = pt (-((√5 - 1) / 4)) (√(10 + 2 * √5) / 4) := by
  have h0 : Real.pi * (2 * ((1 : Fin 5) : ℝ) + 1) / 5 = 3 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Vvec, pt_eq_iff, h0, pc108, ps108]
  exact ⟨rfl, rfl⟩

lemma Vvec_two : Vvec 2 = pt (-1) 0 := by
  have h0 : Real.pi * (2 * ((2 : Fin 5) : ℝ) + 1) / 5 = Real.pi := by norm_num; try ring_nf
  rw [Vvec, pt_eq_iff, h0, Real.cos_pi, Real.sin_pi]
  exact ⟨rfl, rfl⟩

lemma Vvec_three : Vvec 3 = pt (-((√5 - 1) / 4)) (-(√(10 + 2 * √5) / 4)) := by
  have h0 : Real.pi * (2 * ((3 : Fin 5) : ℝ) + 1) / 5 = 7 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Vvec, pt_eq_iff, h0, pc252, ps252]
  exact ⟨rfl, rfl⟩

lemma Vvec_four : Vvec 4 = pt ((1 + √5) / 4) (-(√(10 - 2 * √5) / 4)) := by
  have h0 : Real.pi * (2 * ((4 : Fin 5) : ℝ) + 1) / 5 = 9 * Real.pi / 5 := by norm_num; try ring_nf
  rw [Vvec, pt_eq_iff, h0, pc324, ps324]
  exact ⟨rfl, rfl⟩
/-! ### The relations among the normals and the vertices -/

lemma Nself (j : Fin 5) : dot (Nvec j) (Nvec j) = 1 := by
  have h := Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℝ) / 5)
  simp only [dot, Nvec, pt_zero, pt_one]
  nlinarith [h]

lemma Vself (j : Fin 5) : dot (Vvec j) (Vvec j) = 1 := by
  have h := Real.cos_sq_add_sin_sq (Real.pi * (2 * (j : ℝ) + 1) / 5)
  simp only [dot, Vvec, pt_zero, pt_one]
  nlinarith [h]

lemma dot_smul_right (u : ℝ²) (a : ℝ) (v : ℝ²) : dot u (a • v) = a * dot u v := by
  simp [dot, PiLp.smul_apply]; ring

lemma NV (j : Fin 5) : Nvec j + Nvec (j + 1) = (2 * ((1 + √5) / 4)) • Vvec j := by
  fin_cases j
  · show Nvec 0 + Nvec 1 = (2 * ((1 + √5) / 4)) • Vvec 0
    ext k
    fin_cases k <;>
      simp [Nvec_zero, Nvec_one, Vvec_zero, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 1 + Nvec 2 = (2 * ((1 + √5) / 4)) • Vvec 1
    ext k
    fin_cases k <;>
      simp [Nvec_one, Nvec_two, Vvec_one, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 2 + Nvec 3 = (2 * ((1 + √5) / 4)) • Vvec 2
    ext k
    fin_cases k <;>
      simp [Nvec_two, Nvec_three, Vvec_two, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 3 + Nvec 4 = (2 * ((1 + √5) / 4)) • Vvec 3
    ext k
    fin_cases k <;>
      simp [Nvec_three, Nvec_four, Vvec_three, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 4 + Nvec 0 = (2 * ((1 + √5) / 4)) • Vvec 4
    ext k
    fin_cases k <;>
      simp [Nvec_four, Nvec_zero, Vvec_four, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]

lemma NA (j : Fin 5) : Nvec (j + 2) = (2 * ((√5 - 1) / 4)) • Nvec (j + 1) - Nvec j := by
  fin_cases j
  · show Nvec 2 = (2 * ((√5 - 1) / 4)) • Nvec 1 - Nvec 0
    ext k
    fin_cases k <;>
      simp [Nvec_two, Nvec_one, Nvec_zero, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 3 = (2 * ((√5 - 1) / 4)) • Nvec 2 - Nvec 1
    ext k
    fin_cases k <;>
      simp [Nvec_three, Nvec_two, Nvec_one, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 4 = (2 * ((√5 - 1) / 4)) • Nvec 3 - Nvec 2
    ext k
    fin_cases k <;>
      simp [Nvec_four, Nvec_three, Nvec_two, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 0 = (2 * ((√5 - 1) / 4)) • Nvec 4 - Nvec 3
    ext k
    fin_cases k <;>
      simp [Nvec_zero, Nvec_four, Nvec_three, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 1 = (2 * ((√5 - 1) / 4)) • Nvec 0 - Nvec 4
    ext k
    fin_cases k <;>
      simp [Nvec_one, Nvec_zero, Nvec_four, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]

lemma NB (j : Fin 5) : Nvec (j - 1) = (2 * ((√5 - 1) / 4)) • Nvec j - Nvec (j + 1) := by
  fin_cases j
  · show Nvec 4 = (2 * ((√5 - 1) / 4)) • Nvec 0 - Nvec 1
    ext k
    fin_cases k <;>
      simp [Nvec_four, Nvec_zero, Nvec_one, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 0 = (2 * ((√5 - 1) / 4)) • Nvec 1 - Nvec 2
    ext k
    fin_cases k <;>
      simp [Nvec_zero, Nvec_one, Nvec_two, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 1 = (2 * ((√5 - 1) / 4)) • Nvec 2 - Nvec 3
    ext k
    fin_cases k <;>
      simp [Nvec_one, Nvec_two, Nvec_three, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 2 = (2 * ((√5 - 1) / 4)) • Nvec 3 - Nvec 4
    ext k
    fin_cases k <;>
      simp [Nvec_two, Nvec_three, Nvec_four, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  · show Nvec 3 = (2 * ((√5 - 1) / 4)) • Nvec 4 - Nvec 0
    ext k
    fin_cases k <;>
      simp [Nvec_three, Nvec_four, Nvec_zero, pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]

lemma Nsucc (j : Fin 5) : dot (Nvec j) (Nvec (j + 1)) = ((√5 - 1) / 4) := by
  fin_cases j
  · show dot (Nvec 0) (Nvec 1) = ((√5 - 1) / 4)
    simp [dot, Nvec_zero, Nvec_one, pt_zero, pt_one, PiLp.add_apply, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show dot (Nvec 1) (Nvec 2) = ((√5 - 1) / 4)
    simp [dot, Nvec_one, Nvec_two, pt_zero, pt_one, PiLp.add_apply, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show dot (Nvec 2) (Nvec 3) = ((√5 - 1) / 4)
    simp [dot, Nvec_two, Nvec_three, pt_zero, pt_one, PiLp.add_apply, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show dot (Nvec 3) (Nvec 4) = ((√5 - 1) / 4)
    simp [dot, Nvec_three, Nvec_four, pt_zero, pt_one, PiLp.add_apply, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show dot (Nvec 4) (Nvec 0) = ((√5 - 1) / 4)
    simp [dot, Nvec_four, Nvec_zero, pt_zero, pt_one, PiLp.add_apply, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip

lemma Ndet (j : Fin 5) :
    Nvec j 0 * Nvec (j + 1) 1 - Nvec j 1 * Nvec (j + 1) 0 = √(10 + 2 * √5) / 4 := by
  fin_cases j
  · show Nvec 0 0 * Nvec 1 1 - Nvec 0 1 * Nvec 1 0 = √(10 + 2 * √5) / 4
    simp [Nvec_zero, Nvec_one, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show Nvec 1 0 * Nvec 2 1 - Nvec 1 1 * Nvec 2 0 = √(10 + 2 * √5) / 4
    simp [Nvec_one, Nvec_two, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show Nvec 2 0 * Nvec 3 1 - Nvec 2 1 * Nvec 3 0 = √(10 + 2 * √5) / 4
    simp [Nvec_two, Nvec_three, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show Nvec 3 0 * Nvec 4 1 - Nvec 3 1 * Nvec 4 0 = √(10 + 2 * √5) / 4
    simp [Nvec_three, Nvec_four, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
  · show Nvec 4 0 * Nvec 0 1 - Nvec 4 1 * Nvec 0 0 = √(10 + 2 * √5) / 4
    simp [Nvec_four, Nvec_zero, pt] <;> first | nlinarith [sq5, sqA, sqC, mul_AC, pos5] | skip
/-! ### The spread of the five vertex directions -/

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

/-- The longest chord of the pentagon is its diagonal. -/
lemma V_dist (p q : Fin 5) : ‖Vvec p - Vvec q‖ ≤ 2 * (√(10 + 2 * √5) / 4) := by
  have hsq : ‖Vvec p - Vvec q‖ ^ 2 ≤ (2 * (√(10 + 2 * √5) / 4)) ^ 2 := by
    rw [norm_sq_eq_coords]
    fin_cases p <;> fin_cases q <;>
      simp [Vvec_zero, Vvec_one, Vvec_two, Vvec_three, Vvec_four, pt, PiLp.sub_apply] <;>
      nlinarith [sq5, sqA, sqC, mul_AC, pos5]
  have hnn : (0 : ℝ) ≤ ‖Vvec p - Vvec q‖ := norm_nonneg _
  have hm : (0 : ℝ) ≤ 2 * (√(10 + 2 * √5) / 4) := by positivity
  rw [sq_le_sq] at hsq
  rwa [abs_of_nonneg hnn, abs_of_nonneg hm] at hsq

lemma fin_add_two (j : Fin 5) : ((j + 1) + 1) = j + 2 := by fin_cases j <;> rfl
lemma fin_sub_add_one (j : Fin 5) : ((j - 1) + 1) = j := by fin_cases j <;> rfl

theorem cos36pos : (0 : ℝ) < (1 + √5) / 4 := by positivity

/-- The vertex direction in terms of the two normals. -/
lemma dotV (u : ℝ²) (j : Fin 5) :
    ((1 + √5) / 4) * dot u (Vvec j) = (dot u (Nvec j) + dot u (Nvec (j + 1))) / 2 := by
  have h : Vvec j = (1 / (2 * ((1 + √5) / 4))) • (Nvec j + Nvec (j + 1)) := by
    rw [NV j, smul_smul,
      show (1 / (2 * ((1 + √5) / 4))) * (2 * ((1 + √5) / 4)) = 1 by field_simp, one_smul]
  rw [h, dot_smul_right, dot_add_right]
  field_simp

lemma dotN2 (u : ℝ²) (j : Fin 5) :
    dot u (Nvec (j + 2)) = 2 * ((√5 - 1) / 4) * dot u (Nvec (j + 1)) - dot u (Nvec j) := by
  rw [NA j, dot_sub_right, dot_smul_right]

lemma dotN0 (u : ℝ²) (j : Fin 5) :
    dot u (Nvec (j - 1)) = 2 * ((√5 - 1) / 4) * dot u (Nvec j) - dot u (Nvec (j + 1)) := by
  rw [NB j, dot_sub_right, dot_smul_right]

/-! ### The width of the eroded pentagon -/

/-- **The support bound for a regular pentagon.** A point whose five scalar products with the
normals are at most `rho` has scalar product at most `rho / cos (pi / 5)` times the largest
vertex product. -/
theorem pent_width {rho : ℝ} {u x : ℝ²} (hu : dot u u = 1)
    (hx : ∀ i : Fin 5, dot (Nvec i) x ≤ rho) :
    ∃ j : Fin 5, (∀ i : Fin 5, dot u (Vvec i) ≤ dot u (Vvec j)) ∧
      ((1 + √5) / 4) * dot u x ≤ rho * dot u (Vvec j) := by
  obtain ⟨j, -, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
    (fun i => dot u (Vvec i)) ⟨0, Finset.mem_univ 0⟩
  refine ⟨j, fun i => hjmax i (Finset.mem_univ i), ?_⟩
  set c : ℝ := (√5 - 1) / 4 with hc
  set X : ℝ := dot u (Nvec j) with hX
  set Y : ℝ := dot u (Nvec (j + 1)) with hY
  set a : ℝ := (X - c * Y) / (1 - c ^ 2) with ha
  set b : ℝ := (Y - c * X) / (1 - c ^ 2) with hb
  have hcsq : c ^ 2 < 1 := by rw [hc]; nlinarith [sq5, pos5]
  have hden : (0 : ℝ) < 1 - c ^ 2 := by linarith
  have hXX : a + c * b = X := by
    rw [ha, hb]; field_simp; ring
  have hYY : b + c * a = Y := by
    rw [ha, hb]; field_simp; ring
  have hkey : X - c * Y = a * (1 - c ^ 2) := by
    rw [ha]; field_simp
  have hkey' : Y - c * X = b * (1 - c ^ 2) := by
    rw [hb]; field_simp
  -- the two coefficients of the cone are nonnegative
  have ha0 : 0 ≤ a := by
    have hv : 0 ≤ dot u (Vvec j) - dot u (Vvec (j + 1)) := by
      have hle := hjmax (j + 1) (Finset.mem_univ _)
      linarith
    have hkey1 : ((1 + √5) / 4) * (dot u (Vvec j) - dot u (Vvec (j + 1))) = X - c * Y := by
      rw [mul_sub, dotV u j, dotV u (j + 1), fin_add_two j, dotN2 u j]
      field_simp
      ring
    have hpos : 0 ≤ X - c * Y := by
      rw [← hkey1]
      exact mul_nonneg cos36pos.le hv
    rw [hkey] at hpos
    nlinarith [hpos, hden]
  have hb0 : 0 ≤ b := by
    have hv : 0 ≤ dot u (Vvec j) - dot u (Vvec (j - 1)) := by
      have hle := hjmax (j - 1) (Finset.mem_univ _)
      linarith
    have hkey1 : ((1 + √5) / 4) * (dot u (Vvec j) - dot u (Vvec (j - 1))) = Y - c * X := by
      rw [mul_sub, dotV u j, dotV u (j - 1), fin_sub_add_one j, dotN0 u j]
      field_simp
      ring
    have hpos : 0 ≤ Y - c * X := by
      rw [← hkey1]
      exact mul_nonneg cos36pos.le hv
    rw [hkey'] at hpos
    nlinarith [hpos, hden]
  -- `u` is the cone combination of the two normals
  have hcomb : u = a • Nvec j + b • Nvec (j + 1) := by
    have h1 : dot (u - (a • Nvec j + b • Nvec (j + 1))) (Nvec j) = 0 := by
      rw [dot_sub_left, dot_comb, Nself j, dot_comm (Nvec (j + 1)) (Nvec j), Nsucc j]
      linear_combination -hXX
    have h2 : dot (u - (a • Nvec j + b • Nvec (j + 1))) (Nvec (j + 1)) = 0 := by
      rw [dot_sub_left, dot_comb, Nsucc j, Nself (j + 1), ← hY]
      linear_combination -hYY
    have hdet : Nvec j 0 * Nvec (j + 1) 1 - Nvec j 1 * Nvec (j + 1) 0 ≠ 0 := by
      rw [Ndet j]
      have : (0 : ℝ) < √(10 + 2 * √5) / 4 := by positivity
      linarith
    have hzero := eq_zero_of_dot_eq_zero h1 h2 hdet
    rw [sub_eq_zero] at hzero
    exact hzero
  -- the bound on the scalar product of `x`
  have hux : dot u x = a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x := by
    rw [hcomb, dot_comb]
  have hsum : (a + b) * (1 + c) = X + Y := by
    have h1 : (a + b) * (1 + c) = a + c * b + (b + c * a) := by ring
    rw [h1, hXX, hYY]
  have hXY : X + Y = 2 * ((1 + √5) / 4) * dot u (Vvec j) := by
    have h2 : ((1 + √5) / 4) * dot u (Vvec j) = (X + Y) / 2 := by
      rw [dotV u j]
    linarith [h2]
  have h1c : 1 + c = 2 * ((1 + √5) / 4) * ((1 + √5) / 4) := by
    rw [hc]; nlinarith [sq5]
  have hab : a + b = dot u (Vvec j) / ((1 + √5) / 4) := by
    rw [eq_div_iff (ne_of_gt cos36pos)]
    have hstep : ((a + b) * ((1 + √5) / 4)) * (2 * ((1 + √5) / 4))
        = dot u (Vvec j) * (2 * ((1 + √5) / 4)) := by
      nlinarith [hsum, hXY, h1c]
    exact mul_right_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < 2 * ((1 + √5) / 4))) hstep
  have hle : a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x ≤ (a + b) * rho := by
    have h1 := mul_le_mul_of_nonneg_left (hx j) ha0
    have h2 := mul_le_mul_of_nonneg_left (hx (j + 1)) hb0
    rw [add_mul]
    linarith
  have hc36ab : ((1 + √5) / 4) * (a + b) = dot u (Vvec j) := by
    rw [hab]
    field_simp
  calc ((1 + √5) / 4) * dot u x
      = ((1 + √5) / 4) * (a * dot (Nvec j) x + b * dot (Nvec (j + 1)) x) := by rw [hux]
    _ ≤ ((1 + √5) / 4) * ((a + b) * rho) := mul_le_mul_of_nonneg_left hle cos36pos.le
    _ = rho * dot u (Vvec j) := by rw [← mul_assoc, hc36ab]; ring
/-! ### The diameter of the eroded pentagon -/

lemma dot_neg_right (u v : ℝ²) : dot u (-v) = -dot u v := by
  simp [dot, PiLp.neg_apply]; ring

lemma Nvec_sum (x : ℝ²) : (∑ i : Fin 5, dot (Nvec i) x) = 0 := by
  rw [Fin.sum_univ_five]
  simp only [dot, Nvec_zero, Nvec_one, Nvec_two, Nvec_three, Nvec_four, pt_zero, pt_one]
  nlinarith [sq5, sqA, sqC, mul_AC, pos5]

lemma rho_nonneg {rho : ℝ} {x : ℝ²} (hx : ∀ i : Fin 5, dot (Nvec i) x ≤ rho) : 0 ≤ rho := by
  have hsum0 := Nvec_sum x
  have hle : (∑ i : Fin 5, dot (Nvec i) x) ≤ ∑ _i : Fin 5, rho :=
    Finset.sum_le_sum (fun i _ => hx i)
  rw [hsum0, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

lemma dot_le_dist {u v : ℝ²} (hu : dot u u = 1) : dot u v ≤ ‖v‖ := by
  have h1 := dot_le_norm_mul u v
  have h2 : ‖u‖ = 1 := by
    have h := dot_self_eq u
    rw [hu] at h
    nlinarith [norm_nonneg u]
  rwa [h2, one_mul] at h1

/-- **Two centres in the eroded pentagon are at most the diagonal apart.** -/
theorem pent_diameter {rho : ℝ} {x y : ℝ²}
    (hx : ∀ i : Fin 5, dot (Nvec i) x ≤ rho)
    (hy : ∀ i : Fin 5, dot (Nvec i) y ≤ rho)
    (hsep : 2 ≤ dist x y) :
    2 * ((1 + √5) / 4) ≤ 2 * (√(10 + 2 * √5) / 4) * rho := by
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
  obtain ⟨j1, -, hb1⟩ := pent_width (rho := rho) (u := u) (x := y) hu hy
  obtain ⟨j2, -, hb2⟩ := pent_width (rho := rho) (u := -u) (x := x) hune hx
  have hb2' : ((1 + √5) / 4) * (-dot u x) ≤ rho * (-dot u (Vvec j2)) := by
    have h1 : dot (-u) x = -dot u x := dot_neg_left u x
    have h2 : dot (-u) (Vvec j2) = -dot u (Vvec j2) := dot_neg_left u (Vvec j2)
    rwa [h1, h2] at hb2
  -- combine the two bounds
  have hcomb : ((1 + √5) / 4) * dot u (y - x)
      ≤ rho * (dot u (Vvec j1) - dot u (Vvec j2)) := by
    have h3 : dot u (y - x) = dot u y - dot u x := dot_sub_right u y x
    rw [h3]
    have e1 : ((1 + √5) / 4) * (dot u y - dot u x)
        = ((1 + √5) / 4) * dot u y + ((1 + √5) / 4) * (-dot u x) := by ring
    rw [e1]
    have e2 : rho * (dot u (Vvec j1) - dot u (Vvec j2))
        = rho * dot u (Vvec j1) + rho * (-dot u (Vvec j2)) := by ring
    rw [e2]
    linarith
  -- the spread is at most the diagonal
  have hspread : dot u (Vvec j1) - dot u (Vvec j2) ≤ 2 * (√(10 + 2 * √5) / 4) := by
    have h1 : dot u (Vvec j1) - dot u (Vvec j2) = dot u (Vvec j1 - Vvec j2) := by
      rw [dot_sub_right]
    rw [h1]
    have h2 := dot_le_dist hu (v := Vvec j1 - Vvec j2)
    have hV := V_dist j1 j2
    have h3 : Vvec j1 - Vvec j2 = Vvec j1 - Vvec j2 := rfl
    linarith [h2, hV]
  have hdisteq : dot u (y - x) = dist x y := by
    have h3 : dot u (y - x) = dot u w := by rw [hw]
    rw [h3, hudef, dot_smul_left, dot_self_eq, hwnorm]
    field_simp
  have hc36 : (0 : ℝ) < (1 + √5) / 4 := cos36pos
  have hmul : ((1 + √5) / 4) * dot u (y - x) ≤ rho * (2 * (√(10 + 2 * √5) / 4)) := by
    have h5 := mul_le_mul_of_nonneg_left hspread hrho
    linarith
  rw [hdisteq] at hmul
  have h2 : ((1 + √5) / 4) * 2 ≤ ((1 + √5) / 4) * dist x y :=
    mul_le_mul_of_nonneg_left hsep hc36.le
  linarith
/-! ### The erosion of the pentagon -/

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

/-- A centre one inside every side of the pentagon. -/
lemma pent_erode {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 5 s) (i : Fin 5) :
    dot (Nvec i) c + 1 ≤ s / (2 * Real.tan (Real.pi / 5)) := by
  set co := Real.cos (2 * Real.pi * i / 5) with hco
  set si := Real.sin (2 * Real.pi * i / 5) with hsi
  have hunit : co ^ 2 + si ^ 2 = 1 := by
    rw [hco, hsi]
    exact Real.cos_sq_add_sin_sq _
  have hdotc : dot (Nvec i) c = c 0 * co + c 1 * si := by
    rw [hco, hsi]
    simp only [dot, Nvec, pt_zero, pt_one]
    ring
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * co + c 1 * si + t ≤ s / (2 * Real.tan (Real.pi / 5)) := by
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
      c 0 * co + c 1 * si + 1 ≤ s / (2 * Real.tan (Real.pi / 5)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  have := le_of_forall_pos_le_add key2
  rw [hdotc]
  exact this

/-! ### The closing algebra -/

lemma mul_AC2 : 2 * √(10 - 2 * √5) = (√5 - 1) * √(10 + 2 * √5) := by
  have hsq : (2 * √(10 - 2 * √5)) ^ 2 = ((√5 - 1) * √(10 + 2 * √5)) ^ 2 := by
    nlinarith [sq5, sqA, sqC, mul_AC]
  have h3 : (0 : ℝ) < 2 * √(10 - 2 * √5) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith [sq5]))
  have h2 : (0 : ℝ) < (√5 - 1) * √(10 + 2 * √5) :=
    mul_pos (by nlinarith [pos5, sq5]) (Real.sqrt_pos.mpr (by nlinarith [sq5]))
  have hpos : (0 : ℝ) < 2 * √(10 - 2 * √5) + (√5 - 1) * √(10 + 2 * √5) := by linarith
  nlinarith [sq5, sqA, sqC, mul_AC, hsq, hpos]

lemma tan36 : Real.tan (Real.pi / 5) = (√(10 - 2 * √5) / 4) / ((1 + √5) / 4) := by
  rw [Real.tan_eq_sin_div_cos, psin36, pcos36]

lemma closing : √5 + 2 * √(5 - 2 * √5) - 1
    = 2 * Real.tan (Real.pi / 5) * (1 + ((1 + √5) / 4) / (√(10 + 2 * √5) / 4)) := by
  have hA : (√(10 - 2 * √5) / 4) / ((1 + √5) / 4) = √(5 - 2 * √5) := by
    field_simp
    linarith [mul_b]
  have hC : (0 : ℝ) < √(10 + 2 * √5) := Real.sqrt_pos.mpr (by nlinarith [sq5])
  have hbc : 2 * √(5 - 2 * √5) * (1 + √5) / √(10 + 2 * √5) = √5 - 1 := by
    rw [div_eq_iff hC.ne']
    rw [show 2 * √(5 - 2 * √5) * (1 + √5) = 2 * (√(5 - 2 * √5) * (1 + √5)) by ring,
      mul_b, mul_AC2]
  rw [tan36, hA,
    show ((1 + √5) / 4) / (√(10 + 2 * √5) / 4) = (1 + √5) / √(10 + 2 * √5) by field_simp]
  rw [show 2 * √(5 - 2 * √5) * (1 + (1 + √5) / √(10 + 2 * √5))
      = 2 * √(5 - 2 * √5) + 2 * √(5 - 2 * √5) * (1 + √5) / √(10 + 2 * √5) by ring]
  rw [hbc]
  ring

/-! ### The lower bound -/

theorem cirinpen_2_lower :
    (√5 + 2 * √(5 - 2 * √5) - 1) ∈
      lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 5 s))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  have key0 : (IsometryEquiv.addRight (P.embeddings 0 0)) '' Circle 1 ⊆ RegularPolygon 5 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 0
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have key1 : (IsometryEquiv.addRight (P.embeddings 1 0)) '' Circle 1 ⊆ RegularPolygon 5 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 1
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have h0 : ∀ i : Fin 5, dot (Nvec i) (P.embeddings 0 0)
      ≤ s / (2 * Real.tan (Real.pi / 5)) - 1 := by
    intro i
    have := pent_erode key0 i
    linarith
  have h1 : ∀ i : Fin 5, dot (Nvec i) (P.embeddings 1 0)
      ≤ s / (2 * Real.tan (Real.pi / 5)) - 1 := by
    intro i
    have := pent_erode key1 i
    linarith
  have hsep : 2 ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) :=
    centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
  have hdiam := pent_diameter h0 h1 hsep
  have hs72 : (0:ℝ) < √(10 + 2 * √5) / 4 :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith [sq5])) (by norm_num)
  have hrho : ((1 + √5) / 4) / (√(10 + 2 * √5) / 4) ≤ s / (2 * Real.tan (Real.pi / 5)) - 1 := by
    rw [div_le_iff₀ hs72]
    nlinarith [hdiam]
  have htan : (0:ℝ) < Real.tan (Real.pi / 5) := by
    apply Real.tan_pos_of_pos_of_lt_pi_div_two
    · exact div_pos Real.pi_pos (by norm_num)
    · nlinarith [Real.pi_pos]
  have hspos : (0:ℝ) < 2 * Real.tan (Real.pi / 5) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hrho hspos.le
  have hst : 2 * Real.tan (Real.pi / 5) * (s / (2 * Real.tan (Real.pi / 5)) - 1)
      = s - 2 * Real.tan (Real.pi / 5) := by
    field_simp
  rw [hst] at hmul
  rw [closing]
  nlinarith [hmul]
/-! ### The arrangement -/

lemma sqCv : (√(10 + √5 * 2) : ℝ) ^ 2 = 10 + √5 * 2 := by
  rw [show (10 + √5 * 2 : ℝ) = 10 + 2 * √5 by ring]
  exact sqC

lemma sqAv : (√(10 - √5 * 2) : ℝ) ^ 2 = 10 - √5 * 2 := by
  rw [show (10 - √5 * 2 : ℝ) = 10 - 2 * √5 by ring]
  exact sqA

lemma acv : √(10 + √5 * 2) * √(10 - √5 * 2) = 4 * √5 := by
  rw [show (10 + √5 * 2 : ℝ) = 10 + 2 * √5 by ring,
    show (10 - √5 * 2 : ℝ) = 10 - 2 * √5 by ring, mul_comm]
  exact mul_AC

lemma mul_AC2v : (√5 - 1) * √(10 + √5 * 2) = 2 * √(10 - √5 * 2) := by
  rw [show (10 + √5 * 2 : ℝ) = 10 + 2 * √5 by ring,
    show (10 - √5 * 2 : ℝ) = 10 - 2 * √5 by ring]
  exact mul_AC2.symm

/-- The first centre, at the vertex shared by the sides `0` and `1`. -/
def cen0 : ℝ² := pt ((1 + √5) / √(10 + 2 * √5)) ((√5 - 1) / 2)

/-- The second centre, at the vertex opposite the side `0`. -/
def cen1 : ℝ² := pt (-(4 / √(10 + 2 * √5))) 0

/-- The two centres on a diagonal of the eroded pentagon. -/
def cen : Fin 2 → ℝ² := ![cen0, cen1]

lemma cen_zero : cen 0 = cen0 := rfl
lemma cen_one : cen 1 = cen1 := rfl

lemma cen0_in : ∀ i : Fin 5, dot (Nvec i) cen0 ≤ (1 + √5) / √(10 + 2 * √5) := by
  have hC : (0 : ℝ) < √(10 + 2 * √5) := Real.sqrt_pos.mpr (by nlinarith [sq5])
  intro i
  fin_cases i
  · show dot (Nvec 0) cen0 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen0, Nvec_zero, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 1) cen0 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen0, Nvec_one, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 2) cen0 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen0, Nvec_two, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 3) cen0 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen0, Nvec_three, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 4) cen0 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen0, Nvec_four, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]

lemma cen1_in : ∀ i : Fin 5, dot (Nvec i) cen1 ≤ (1 + √5) / √(10 + 2 * √5) := by
  have hC : (0 : ℝ) < √(10 + 2 * √5) := Real.sqrt_pos.mpr (by nlinarith [sq5])
  intro i
  fin_cases i
  · show dot (Nvec 0) cen1 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen1, Nvec_zero, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 1) cen1 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen1, Nvec_one, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 2) cen1 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen1, Nvec_two, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 3) cen1 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen1, Nvec_three, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]
  · show dot (Nvec 4) cen1 ≤ (1 + √5) / √(10 + 2 * √5)
    simp only [dot, cen1, Nvec_four, pt_zero, pt_one]
    field_simp
    try rw [sqCv]
    try rw [sqAv]
    try rw [acv]
    try rw [mul_AC2v]
    nlinarith [sq5, pos5]

lemma cen_dist : dist cen0 cen1 = 2 := by
  have hsq : dist cen0 cen1 ^ 2 = 4 := by
    rw [dist_sq_eq]
    simp only [cen0, cen1, pt_zero, pt_one, PiLp.sub_apply]
    have hC : (0 : ℝ) < √(10 + 2 * √5) := Real.sqrt_pos.mpr (by nlinarith [sq5])
    field_simp
    try rw [sqCv]
    nlinarith [sq5, pos5]
  have hnn : (0 : ℝ) ≤ dist cen0 cen1 := dist_nonneg
  nlinarith [hsq, hnn, sq_nonneg (dist cen0 cen1 - 2)]

lemma dotNvec (q : ℝ²) (i : Fin 5) :
    dot (Nvec i) q
      = q 0 * Real.cos (2 * Real.pi * i / ((5 : ℕ) : ℝ))
        + q 1 * Real.sin (2 * Real.pi * i / ((5 : ℕ) : ℝ)) := by
  simp only [dot, Nvec, pt_zero, pt_one]
  ring

/-- A point one inside every side of the pentagon carries its unit disk into it. -/
lemma disk_in_pent {s : ℝ} {c : ℝ²}
    (h : ∀ i : Fin 5, dot (Nvec i) c + 1 ≤ s / (2 * Real.tan (Real.pi / 5))) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ RegularPolygon 5 s := by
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

theorem cirinpen_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 5 s))}
      (√5 + 2 * √(5 - 2 * √5) - 1) := by
  have hVrho : √5 + 2 * √(5 - 2 * √5) - 1
      = 2 * Real.tan (Real.pi / 5) * (1 + (1 + √5) / √(10 + 2 * √5)) := by
    rw [closing]
    have h1 : ((1 + √5) / 4) / (√(10 + 2 * √5) / 4) = (1 + √5) / √(10 + 2 * √5) := by
      have hC : (0 : ℝ) < √(10 + 2 * √5) := Real.sqrt_pos.mpr (by nlinarith [sq5])
      field_simp
    rw [h1]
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
      refine disk_in_pent ?_
      intro k
      have hc : (√5 + 2 * √(5 - 2 * √5) - 1) / (2 * Real.tan (Real.pi / 5))
          = 1 + (1 + √5) / √(10 + 2 * √5) := by
        rw [hVrho]
        have ht : Real.tan (Real.pi / 5) ≠ 0 := by
          apply ne_of_gt
          apply Real.tan_pos_of_pos_of_lt_pi_div_two
          · exact div_pos Real.pi_pos (by norm_num)
          · nlinarith [Real.pi_pos]
        field_simp
      rw [hc]
      fin_cases i
      · change dot (Nvec k) cen0 + 1 ≤ 1 + (1 + √5) / √(10 + 2 * √5)
        have := cen0_in k
        linarith
      · change dot (Nvec k) cen1 + 1 ≤ 1 + (1 + √5) / √(10 + 2 * √5)
        have := cen1_in k
        linarith
  · exact cirinpen_2_lower

end

end SquarePacking
