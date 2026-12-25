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
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

open scoped NNReal
open Set Metric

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


/-- the square of the distance, in the two coordinates -/
lemma dist_sq_eq (q c : ℝ²) :
    dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Real.sq_sqrt (by positivity)]

/-- the square of the norm, in the two coordinates -/
lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simpa using dist_sq_eq q 0

/-- a point is in a circle exactly when it is nearer to the centre than the radius -/
lemma mem_circle_iff {R : ℝ≥0} {p : ℝ²} : p ∈ Circle R ↔ ‖p‖ < (R : ℝ) := by
  have hp := norm_sq_eq_coords p
  have hR : (0 : ℝ) ≤ (R : ℝ) := R.coe_nonneg
  have hn : (0 : ℝ) ≤ ‖p‖ := norm_nonneg p
  rw [Circle, mem_ofPred_eq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hsq : (R : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith
    nlinarith
  · intro h
    have hsq : ‖p‖ ^ 2 < (R : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- the image of the open unit disk by an isometry is the open disk about the image of the centre -/
lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_circle_iff] at hp
    rw [mem_ofPred_eq, φ.dist_eq, dist_zero_right]
    exact hp
  · intro hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [mem_circle_iff, ← dist_zero_right (φ.symm q)]
    have h : dist (φ.symm q) (φ.symm (φ 0)) = dist q (φ 0) := φ.symm.dist_eq q (φ 0)
    rw [φ.symm_apply_apply] at h
    rw [h]
    simpa using hq

/-- a piece inside a circle leaves its centre at least one inside -/
lemma centre_far_from_border {R : ℝ≥0} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Circle R) :
    dist (φ 0) 0 + 1 ≤ (R : ℝ) := by
  set c : ℝ² := φ 0 with hcdef
  have hmem : ∀ q : ℝ², dist q c < 1 → q ∈ Circle R := by
    intro q hq
    exact h (by rw [image_circle_one]; exact hq)
  have hRc : ‖c‖ < (R : ℝ) := by
    have hmem0 : c ∈ Circle R := hmem c (by simp)
    rwa [mem_circle_iff] at hmem0
  rw [dist_zero_right]
  have key : ∀ t : ℝ, 0 < t → t < 1 → ‖c‖ + t < (R : ℝ) := by
    intro t ht0 ht1
    by_cases hzero : c = 0
    · rw [hzero, norm_zero, zero_add]
      have hpt : dist (c + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) c < 1 := by
        rw [hzero, zero_add, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0]
        simpa using ht1
      have hc2 : c + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Circle R := hmem _ hpt
      rw [mem_circle_iff, hzero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hc2
      simpa using hc2
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hzero
      have hpt : dist (c + (t / ‖c‖) • c) c < 1 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < t / ‖c‖)]
        field_simp
        linarith
      have hc2 : c + (t / ‖c‖) • c ∈ Circle R := hmem _ hpt
      rw [mem_circle_iff] at hc2
      have hnorm : ‖c + (t / ‖c‖) • c‖ = ‖c‖ + t := by
        rw [show c + (t / ‖c‖) • c = (1 + t / ‖c‖) • c by rw [add_smul, one_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp
      rwa [hnorm] at hc2
  by_contra hlt
  push Not at hlt
  set t : ℝ := ((R : ℝ) - ‖c‖ + 1) / 2 with htdef
  have ht0 : 0 < t := by rw [htdef]; linarith
  have ht1 : t < 1 := by rw [htdef]; linarith
  have hb := key t ht0 ht1
  rw [htdef] at hb
  linarith

/-- two disjoint disks of radius one have centres at least two apart -/
lemma centres_apart {φ ψ : ℝ² ≃ᵢ ℝ²}
    (h : Disjoint (φ '' Circle 1) (ψ '' Circle 1)) :
    2 ≤ dist (φ 0) (ψ 0) := by
  by_contra hlt
  push Not at hlt
  rw [image_circle_one, image_circle_one, disjoint_left] at h
  have hhalf : ‖(2 : ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ (φ 0) (ψ 0)) (φ 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ (φ 0) (ψ 0)) (ψ 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact h hm0 hm1

theorem cirincir_2_lower_bound :
    (2) ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (Circle (Real.toNNReal s)))} := by
  intro s hs
  rcases hs with ⟨P⟩
  by_cases hs0 : 0 ≤ s
  · rw [← Real.coe_toNNReal s hs0]
    have h0 := centre_far_from_border (R := Real.toNNReal s) (φ := P.embeddings 0) (P.inside 0)
    have h1 := centre_far_from_border (R := Real.toNNReal s) (φ := P.embeddings 1) (P.inside 1)
    rw [dist_zero_right] at h0 h1
    have hd : 2 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) :=
      centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
    have htri := dist_triangle (P.embeddings 0 0) 0 (P.embeddings 1 0)
    rw [dist_zero_right, dist_comm 0 (P.embeddings 1 0), dist_zero_right] at htri
    linarith
  · push Not at hs0
    have hzero : (Real.toNNReal s : ℝ) = 0 := by
      rw [Real.toNNReal_of_nonpos (le_of_lt hs0)]
      simp
    have h := centre_far_from_border (R := Real.toNNReal s) (φ := P.embeddings 0) (P.inside 0)
    rw [hzero] at h
    have hnn := dist_nonneg (x := P.embeddings 0 0) (y := (0 : ℝ²))
    linarith

end SquarePacking
