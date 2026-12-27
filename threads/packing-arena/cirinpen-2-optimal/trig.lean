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

lemma sq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma pos5 : (0:ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)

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
      rw [show (2:ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
    rw [h, psin36, Real.cos_pi_div_five]
    rw [show (4 * (2 * (√(10 - 2 * √5) / 4) * ((1 + √5) / 4))) ^ 2
        = (√(10 - 2 * √5)) ^ 2 * (1 + √5) ^ 2 / 4 by ring]
    rw [Real.sq_sqrt (by nlinarith [sq5, pos5])]
    nlinarith [sq5]
  have h4 : 4 * Real.sin (2 * Real.pi / 5) = √(10 + 2 * √5) := by
    rw [← hsq, Real.sqrt_sq (by linarith [hpos])]
  linarith [h4]
