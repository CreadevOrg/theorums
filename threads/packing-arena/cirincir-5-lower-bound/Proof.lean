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

/-- a coordinate difference is at most the distance -/
lemma coord_le_dist (q c : ℝ²) (j : Fin 2) : |q j - c j| ≤ dist q c := by
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hds : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := dist_sq_eq q c
  have key : |q j - c j| ^ 2 ≤ dist q c ^ 2 := by
    rw [hds, sq_abs]
    rcases hj with rfl | rfl
    · nlinarith [sq_nonneg (q 1 - c 1)]
    · nlinarith [sq_nonneg (q 0 - c 0)]
  nlinarith [abs_nonneg (q j - c j), (dist_nonneg : (0:ℝ) ≤ dist q c)]

/-- the dot product, in the two coordinates -/
noncomputable def dot (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

/-- the cross product, in the two coordinates -/
noncomputable def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

/-- the distance through the dot product -/
lemma dist_sq_dot (u v : ℝ²) : dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * dot u v := by
  rw [dist_sq_eq, norm_sq_eq_coords, norm_sq_eq_coords, dot]
  ring

/-- in the plane, the dot product of two vectors is read through any third one -/
lemma dot_mul_norm_sq (w u v : ℝ²) :
    dot u v * ‖w‖ ^ 2 = dot w u * dot w v + cross w u * cross w v := by
  rw [dot, dot, dot, cross, cross, norm_sq_eq_coords]
  ring

/-- four vectors in the plane have a pair whose dot product is not negative -/
lemma exists_dot_nonneg (v : Fin 4 → ℝ²) :
    ∃ i j : Fin 4, i ≠ j ∧ 0 ≤ dot (v i) (v j) := by
  by_contra h
  push Not at h
  have hv0 : v 0 ≠ 0 := by
    intro hzero
    have := h 0 1 (by decide)
    rw [hzero, dot] at this
    norm_num at this
  have hpos : 0 < ‖v 0‖ ^ 2 := by
    have := norm_pos_iff.mpr hv0
    positivity
  have hcross : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      cross (v 0) (v i) * cross (v 0) (v j) < 0 := by
    intro i j hi hj hij
    have hid := dot_mul_norm_sq (v 0) (v i) (v j)
    have hai : dot (v 0) (v i) < 0 := h 0 i (Ne.symm hi)
    have haj : dot (v 0) (v j) < 0 := h 0 j (Ne.symm hj)
    have hdots : dot (v i) (v j) < 0 := h i j hij
    have hprod : 0 < dot (v 0) (v i) * dot (v 0) (v j) :=
      mul_pos_of_neg_of_neg hai haj
    nlinarith [hid, hpos, hprod]
  have c1 := hcross 1 2 (by decide) (by decide) (by decide)
  have c2 := hcross 2 3 (by decide) (by decide) (by decide)
  have c3 := hcross 1 3 (by decide) (by decide) (by decide)
  nlinarith [c1, c2, c3, sq_nonneg (cross (v 0) (v 2))]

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

/-- a disk of radius one about a centre at most `R - 1` from the origin stays in `Circle R` -/
lemma shift_subset_circle {R : ℝ≥0} {v : ℝ²} (h : ‖v‖ + 1 ≤ (R : ℝ)) :
    (IsometryEquiv.addRight v) '' Circle 1 ⊆ Circle R := by
  intro q hq
  have hqv : dist q v < 1 := by
    have h0 : (IsometryEquiv.addRight v) 0 = v := by simp
    rw [image_circle_one, h0] at hq
    simpa using hq
  rw [mem_circle_iff]
  calc ‖q‖ ≤ dist q v + ‖v‖ := by
        rw [dist_eq_norm]
        simpa using norm_add_le (q - v) v
    _ < 1 + ‖v‖ := by linarith
    _ ≤ (R : ℝ) := by linarith [h]

/-- two disks of radius one whose centres are two apart do not meet -/
lemma shift_disjoint {v w : ℝ²} (h : 2 ≤ dist v w) :
    Disjoint ((IsometryEquiv.addRight v) '' Circle 1) ((IsometryEquiv.addRight w) '' Circle 1) := by
  rw [image_circle_one, image_circle_one, disjoint_left]
  intro q hq0 hq1
  have h0 : (IsometryEquiv.addRight v) 0 = v := by simp
  have h1 : (IsometryEquiv.addRight w) 0 = w := by simp
  rw [h0] at hq0
  rw [h1] at hq1
  have hq0' : dist q v < 1 := hq0
  have hq1' : dist q w < 1 := hq1
  have ht := dist_triangle v q w
  rw [dist_comm v q] at ht
  linarith


/-- the same for five vectors: any four of them already have the pair -/
lemma exists_dot_nonneg_five (v : Fin 5 → ℝ²) :
    ∃ i j : Fin 5, i ≠ j ∧ 0 ≤ dot (v i) (v j) := by
  obtain ⟨i, j, hij, h⟩ := exists_dot_nonneg (fun k : Fin 4 => v (Fin.castLE (by omega) k))
  exact ⟨Fin.castLE (by omega) i, Fin.castLE (by omega) j, by simpa using hij, h⟩

theorem cirincir_5_lower_bound :
    (1 + √2) ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 5 (Circle 1) (Circle (Real.toNNReal s)))} := by
  intro s hs
  rcases hs with ⟨P⟩
  by_cases hs0 : 0 ≤ s
  · rw [← Real.coe_toNNReal s hs0]
    obtain ⟨i, j, hij, hnn⟩ := exists_dot_nonneg_five (fun i => P.embeddings i 0)
    have hi := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings i) (P.inside i)
    have hj := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings j) (P.inside j)
    rw [dist_zero_right] at hi hj
    have hd : 2 ≤ dist (P.embeddings i 0) (P.embeddings j 0) :=
      centres_apart (P.disjoint hij)
    have hdsq : dist (P.embeddings i 0) (P.embeddings j 0) ^ 2
        ≤ 2 * ((s.toNNReal : ℝ) - 1) ^ 2 := by
      rw [dist_sq_dot]
      nlinarith [norm_nonneg (P.embeddings i 0), norm_nonneg (P.embeddings j 0),
        sq_nonneg (‖P.embeddings i 0‖ - ((s.toNNReal : ℝ) - 1)),
        sq_nonneg (‖P.embeddings j 0‖ - ((s.toNNReal : ℝ) - 1))]
    have h4 : 4 ≤ dist (P.embeddings i 0) (P.embeddings j 0) ^ 2 := by nlinarith
    have hR1 : 0 ≤ (s.toNNReal : ℝ) - 1 := by
      have hn := norm_nonneg (P.embeddings i 0)
      linarith
    have h2 : 2 ≤ ((s.toNNReal : ℝ) - 1) ^ 2 := by nlinarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt : Real.sqrt 2 ≤ (s.toNNReal : ℝ) - 1 := by
      by_contra hlt
      push Not at hlt
      have : ((s.toNNReal : ℝ) - 1) ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith
      linarith
    linarith
  · push Not at hs0
    have hzero : (Real.toNNReal s : ℝ) = 0 := by
      rw [Real.toNNReal_of_nonpos (le_of_lt hs0)]
      simp
    have h := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings 0) (P.inside 0)
    rw [hzero, dist_zero_right] at h
    have hnn := norm_nonneg (P.embeddings 0 0)
    linarith

end SquarePacking
