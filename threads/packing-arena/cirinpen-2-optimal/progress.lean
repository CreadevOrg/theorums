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
/-! ### Points by coordinates -/

/-- The point with coordinates `a` and `b`. -/
def pt (a b : ℝ) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) b

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by
  simp [pt, PiLp.add_apply]

@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by
  simp [pt, PiLp.add_apply]

lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, sq]

lemma dist_sq_eq (q c : ℝ²) : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, sq]

@[simp] lemma norm_pt_x (a : ℝ) : ‖pt a 0‖ = |a| := by
  have h := norm_sq_eq_coords (pt a 0)
  simp only [pt_zero, pt_one, sq] at h
  nlinarith [norm_nonneg (pt a 0), abs_nonneg a, sq_abs a]

@[simp] lemma norm_pt_y (b : ℝ) : ‖pt 0 b‖ = |b| := by
  have h := norm_sq_eq_coords (pt 0 b)
  simp only [pt_zero, pt_one, sq] at h
  nlinarith [norm_nonneg (pt 0 b), abs_nonneg b, sq_abs b]

/-! ### Generic lemmas -/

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

/-- Each coordinate difference of two points is at most their distance. -/
lemma coord_abs_le_dist (q c : ℝ²) : |q 0 - c 0| ≤ dist q c ∧ |q 1 - c 1| ≤ dist q c := by
  have hsub0 : (q - c) 0 = q 0 - c 0 := PiLp.sub_apply ..
  have hsub1 : (q - c) 1 = q 1 - c 1 := PiLp.sub_apply ..
  have hsum : ‖q - c‖ ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsub0, hsub1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hd : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := dist_sq_eq q c
  have hdnn : (0:ℝ) ≤ dist q c := dist_nonneg
  constructor
  · nlinarith [sq_nonneg (q 1 - c 1), abs_nonneg (q 0 - c 0), sq_abs (q 0 - c 0),
      hdnn, hsum, hd]
  · nlinarith [sq_nonneg (q 0 - c 0), abs_nonneg (q 1 - c 1), sq_abs (q 1 - c 1),
      hdnn, hsum, hd]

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

lemma shift_disjoint {v w : ℝ²} (h : 2 ≤ dist v w) :
    Disjoint ((IsometryEquiv.addRight v) '' Circle 1) ((IsometryEquiv.addRight w) '' Circle 1) := by
  rw [image_circle_one, image_circle_one, Set.disjoint_left]
  intro q h1 h2
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at h1 h2
  have hd : dist v w ≤ dist v q + dist q w := dist_triangle v q w
  rw [dist_comm v q] at hd
  linarith


/-- A centre one inside every side of the hexagon. -/
lemma polygon_erode {k : ℕ} {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon k s) (i : Fin k) :
    c 0 * Real.cos (2 * Real.pi * i / k) + c 1 * Real.sin (2 * Real.pi * i / k) + 1
      ≤ s / (2 * Real.tan (Real.pi / k)) := by
  have hunit : Real.cos (2 * Real.pi * i / k) ^ 2 + Real.sin (2 * Real.pi * i / k) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * Real.cos (2 * Real.pi * i / k) + c 1 * Real.sin (2 * Real.pi * i / k) + t
        ≤ s / (2 * Real.tan (Real.pi / k)) := by
    intro t ht0 ht1
    have hmem : pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
        (c 1 + t * Real.sin (2 * Real.pi * i / k)) ∈ (IsometryEquiv.addRight c) '' Circle 1 := by
      rw [image_circle_one]
      simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add]
      have hsq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
          (c 1 + t * Real.sin (2 * Real.pi * i / k))) c ^ 2 = t ^ 2 := by
        rw [dist_sq_eq]
        simp
        nlinarith [hunit]
      have hnn : 0 ≤ dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
          (c 1 + t * Real.sin (2 * Real.pi * i / k))) c := dist_nonneg
      have heq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
          (c 1 + t * Real.sin (2 * Real.pi * i / k))) c = t := by
        have h1 : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
            (c 1 + t * Real.sin (2 * Real.pi * i / k))) c
            = Real.sqrt (dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / k))
              (c 1 + t * Real.sin (2 * Real.pi * i / k))) c ^ 2) := (Real.sqrt_sq hnn).symm
        rw [h1, hsq, Real.sqrt_sq ht0]
      rw [heq]
      exact ht1
    have hh := h hmem i
    simp only [RegularPolygon, Set.mem_ofPred_eq] at hh
    simp only [pt_zero, pt_one] at hh
    nlinarith [hunit, hh]
  have key2 : ∀ eps : ℝ, 0 < eps →
      c 0 * Real.cos (2 * Real.pi * i / k) + c 1 * Real.sin (2 * Real.pi * i / k) + 1
        ≤ s / (2 * Real.tan (Real.pi / k)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  exact le_of_forall_pos_le_add key2


/-! ### The five sides of the regular pentagon -/

lemma pcos36 : Real.cos (Real.pi / 5) = (1 + √5) / 4 := Real.cos_pi_div_five

lemma pc0 : Real.cos (2 * Real.pi * ((0 : Fin 5) : ℝ) / 5) = 1 := by simp
lemma ps0 : Real.sin (2 * Real.pi * ((0 : Fin 5) : ℝ) / 5) = 0 := by simp
lemma pc1 : Real.cos (2 * Real.pi * ((1 : Fin 5) : ℝ) / 5) = (√5 - 1) / 4 := by
  have harg : 2 * Real.pi * ((1 : Fin 5) : ℝ) / 5 = 2 * Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, pcos72]
lemma ps1 : Real.sin (2 * Real.pi * ((1 : Fin 5) : ℝ) / 5) = √(10 + 2 * √5) / 4 := by
  have harg : 2 * Real.pi * ((1 : Fin 5) : ℝ) / 5 = 2 * Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, psin72]
lemma pc2 : Real.cos (2 * Real.pi * ((2 : Fin 5) : ℝ) / 5) = -((1 + √5) / 4) := by
  have harg : 2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 = Real.pi - Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, Real.cos_pi_sub, pcos36]
lemma ps2 : Real.sin (2 * Real.pi * ((2 : Fin 5) : ℝ) / 5) = √(10 - 2 * √5) / 4 := by
  have harg : 2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 = Real.pi - Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, Real.sin_pi_sub, psin36]
lemma pc3 : Real.cos (2 * Real.pi * ((3 : Fin 5) : ℝ) / 5) = -((1 + √5) / 4) := by
  have harg : 2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 = Real.pi / 5 + Real.pi := by
    norm_num
    try ring_nf
  rw [harg, Real.cos_add_pi, pcos36]
lemma ps3 : Real.sin (2 * Real.pi * ((3 : Fin 5) : ℝ) / 5) = -(√(10 - 2 * √5) / 4) := by
  have harg : 2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 = Real.pi / 5 + Real.pi := by
    norm_num
    try ring_nf
  rw [harg, Real.sin_add_pi, psin36]
lemma pc4 : Real.cos (2 * Real.pi * ((4 : Fin 5) : ℝ) / 5) = (√5 - 1) / 4 := by
  have harg : 2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, Real.cos_two_pi_sub, pcos72]
lemma ps4 : Real.sin (2 * Real.pi * ((4 : Fin 5) : ℝ) / 5) = -(√(10 + 2 * √5) / 4) := by
  have harg : 2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    norm_num
    try ring_nf
  rw [harg, Real.sin_two_pi_sub, psin72]

/-- The five sides of the pentagon, each with the margin of one taken off. -/
lemma pent_five {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 5 s) :
    c 0 ≤ s / (2 * Real.tan (Real.pi / 5)) - 1 ∧
    (c 0 * ((√5 - 1) / 4) + c 1 * (√(10 + 2 * √5) / 4) ≤ s / (2 * Real.tan (Real.pi / 5)) - 1) ∧
    (-(c 0 * ((1 + √5) / 4)) + c 1 * (√(10 - 2 * √5) / 4)
        ≤ s / (2 * Real.tan (Real.pi / 5)) - 1) ∧
    (-(c 0 * ((1 + √5) / 4)) - c 1 * (√(10 - 2 * √5) / 4)
        ≤ s / (2 * Real.tan (Real.pi / 5)) - 1) ∧
    (c 0 * ((√5 - 1) / 4) - c 1 * (√(10 + 2 * √5) / 4)
        ≤ s / (2 * Real.tan (Real.pi / 5)) - 1) := by
  have k : ∀ i : Fin 5, c 0 * Real.cos (2 * Real.pi * i / 5)
      + c 1 * Real.sin (2 * Real.pi * i / 5) ≤ s / (2 * Real.tan (Real.pi / 5)) - 1 := by
    intro i
    have hh := polygon_erode h i
    linarith
  have hi : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    intro i
    fin_cases i <;> simp
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have k4 := k 4
  rw [pc0, ps0] at k0
  rw [pc1, ps1] at k1
  rw [pc2, ps2] at k2
  rw [pc3, ps3] at k3
  rw [pc4, ps4] at k4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
