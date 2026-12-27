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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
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

/-- The larger of `|p + q|` and `|p - q|` is `|p| + |q|`. -/
lemma oct_diag {p q M : ℝ} (h1 : |p + q| ≤ M) (h2 : |p - q| ≤ M) : |p| + |q| ≤ M := by
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hp, abs_of_nonneg hq]
    have := (abs_le.mp h1).2
    linarith
  · rw [abs_of_nonneg hp, abs_of_nonpos hq]
    have := (abs_le.mp h2).2
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonneg hq]
    have := (abs_le.mp h2).1
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonpos hq]
    have := (abs_le.mp h1).1
    linarith

lemma r2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma r2pos : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
lemma r2gt : (1:ℝ) < √2 := by nlinarith [r2sq, r2pos]

/-- `a^2 + b^2 ≤ (4 - 2√2) M^2` for two nonnegative numbers at most `M` whose sum is at most
`√2 M`: the sharp constant of the octagon. -/
lemma oct_two {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hM : 0 ≤ M)
    (ha : a ≤ M) (hb : b ≤ M) (hs : a + b ≤ √2 * M) :
    a^2 + b^2 ≤ (4 - 2*√2) * M^2 := by
  by_cases hc : b ≤ (√2 - 1) * M
  · have ha2 : a^2 ≤ M^2 := by nlinarith [ha0, ha, hM]
    have hb2 : b^2 ≤ ((√2 - 1) * M)^2 := by nlinarith [hb0, hb, hc, r2gt, hM]
    nlinarith [ha2, hb2, r2sq]
  · push Not at hc
    have hprod : (b - (√2 - 1) * M) * (b - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hkey : (0:ℝ) ≤ √2 * M - b := by linarith
    have h1 : a^2 ≤ a * (√2 * M - b) := by nlinarith [ha, ha0]
    have h2' : a * (√2 * M - b) ≤ (√2 * M - b)^2 := by nlinarith [ha, ha0, hkey]
    nlinarith [h1, h2', hprod, hM, r2sq, hb0]

/-- The width bound for a regular octagon: four linear forms bounded by `M` force the point to
lie within `(4 - 2√2) M^2` of the origin. -/
lemma oct_bound {dx dy M : ℝ} (hM : 0 ≤ M)
    (hdx : |dx| ≤ M) (hdy : |dy| ≤ M)
    (hplus : |dx * (√2/2) + dy * (√2/2)| ≤ M)
    (hminus : |dx * (-(√2/2)) + dy * (√2/2)| ≤ M) :
    dx^2 + dy^2 ≤ (4 - 2*√2) * M^2 := by
  have hcp : (0:ℝ) < √2 / 2 := by positivity
  have hsum : |dx + dy| ≤ √2 * M := by
    have hEq : dx * (√2/2) + dy * (√2/2) = (dx + dy) * (√2/2) := by ring
    have habs : |(dx + dy) * (√2/2)| = |dx + dy| * (√2/2) := by
      rw [abs_mul, abs_of_pos hcp]
    have hp : |dx + dy| * (√2/2) ≤ M := by
      rw [← habs, ← hEq]
      exact hplus
    nlinarith [mul_le_mul_of_nonneg_right hp (le_of_lt r2pos), r2sq]
  have hdif : |dx - dy| ≤ √2 * M := by
    have hEq : dx * (-(√2/2)) + dy * (√2/2) = (dy - dx) * (√2/2) := by ring
    have habs : |(dy - dx) * (√2/2)| = |dy - dx| * (√2/2) := by
      rw [abs_mul, abs_of_pos hcp]
    have hp : |dy - dx| * (√2/2) ≤ M := by
      rw [← habs, ← hEq]
      exact hminus
    have h' : |dx - dy| = |dy - dx| := abs_sub_comm dx dy
    rw [h']
    nlinarith [mul_le_mul_of_nonneg_right hp (le_of_lt r2pos), r2sq]
  have hs : |dx| + |dy| ≤ √2 * M := oct_diag hsum hdif
  rw [← sq_abs dx, ← sq_abs dy]
  exact oct_two (abs_nonneg dx) (abs_nonneg dy) hM hdx hdy hs

/-! ### The sides of the regular octagon -/

/-- `tan (π / 8) = √2 - 1`, from the double-angle formula and `tan (π / 4) = 1`. -/
lemma tan_pi_div_eight : Real.tan (Real.pi / 8) = √2 - 1 := by
  have h := Real.tan_two_mul (x := Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  set t := Real.tan (Real.pi / 8) with ht
  have hpos : 0 < t := by
    rw [ht]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
  have hne : 1 - t ^ 2 ≠ 0 := by
    intro hc
    rw [ht, hc, div_zero] at h
    norm_num at h
  field_simp at h
  have hsq : (t + 1) ^ 2 = 2 := by linarith
  have hroot : t + 1 = √2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [hsq, this, Real.sqrt_nonneg 2, sq_nonneg (t + 1 - √2)]
  linarith

lemma oct_support (s : ℝ) : s / (2 * Real.tan (Real.pi / 8)) = s * (√2 + 1) / 2 := by
  rw [tan_pi_div_eight]
  have hpos : (0:ℝ) < √2 - 1 := by nlinarith [r2pos, r2sq]
  have hne : (2 * (√2 - 1)) ≠ 0 := by positivity
  rw [div_eq_iff hne]
  have hkey : (√2 - 1) * (√2 + 1) = 1 := by nlinarith [r2sq]
  refine (calc s * (√2 + 1) / 2 * (2 * (√2 - 1)) = s * ((√2 - 1) * (√2 + 1)) := by ring
    _ = s * 1 := by rw [hkey]
    _ = s := by ring).symm

lemma octc0 : Real.cos (2 * Real.pi * ((0 : Fin 8) : ℝ) / 8) = 1 := by
  have harg : 2 * Real.pi * ((0 : Fin 8) : ℝ) / 8 = 0 := by norm_num
  rw [harg, Real.cos_zero]
lemma octs0 : Real.sin (2 * Real.pi * ((0 : Fin 8) : ℝ) / 8) = 0 := by
  have harg : 2 * Real.pi * ((0 : Fin 8) : ℝ) / 8 = 0 := by norm_num
  rw [harg, Real.sin_zero]
lemma octc1 : Real.cos (2 * Real.pi * ((1 : Fin 8) : ℝ) / 8) = √2 / 2 := by
  have harg : 2 * Real.pi * ((1 : Fin 8) : ℝ) / 8 = Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_div_four]
lemma octs1 : Real.sin (2 * Real.pi * ((1 : Fin 8) : ℝ) / 8) = √2 / 2 := by
  have harg : 2 * Real.pi * ((1 : Fin 8) : ℝ) / 8 = Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_div_four]
lemma octc2 : Real.cos (2 * Real.pi * ((2 : Fin 8) : ℝ) / 8) = 0 := by
  have harg : 2 * Real.pi * ((2 : Fin 8) : ℝ) / 8 = Real.pi / 2 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_div_two]
lemma octs2 : Real.sin (2 * Real.pi * ((2 : Fin 8) : ℝ) / 8) = 1 := by
  have harg : 2 * Real.pi * ((2 : Fin 8) : ℝ) / 8 = Real.pi / 2 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_div_two]
lemma octc3 : Real.cos (2 * Real.pi * ((3 : Fin 8) : ℝ) / 8) = -(√2 / 2) := by
  have harg : 2 * Real.pi * ((3 : Fin 8) : ℝ) / 8 = Real.pi - Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
lemma octs3 : Real.sin (2 * Real.pi * ((3 : Fin 8) : ℝ) / 8) = √2 / 2 := by
  have harg : 2 * Real.pi * ((3 : Fin 8) : ℝ) / 8 = Real.pi - Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four]
lemma octc4 : Real.cos (2 * Real.pi * ((4 : Fin 8) : ℝ) / 8) = -1 := by
  have harg : 2 * Real.pi * ((4 : Fin 8) : ℝ) / 8 = Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi]
lemma octs4 : Real.sin (2 * Real.pi * ((4 : Fin 8) : ℝ) / 8) = 0 := by
  have harg : 2 * Real.pi * ((4 : Fin 8) : ℝ) / 8 = Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi]
lemma octc5 : Real.cos (2 * Real.pi * ((5 : Fin 8) : ℝ) / 8) = -(√2 / 2) := by
  have harg : 2 * Real.pi * ((5 : Fin 8) : ℝ) / 8 = Real.pi / 4 + Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.cos_add_pi, Real.cos_pi_div_four]
lemma octs5 : Real.sin (2 * Real.pi * ((5 : Fin 8) : ℝ) / 8) = -(√2 / 2) := by
  have harg : 2 * Real.pi * ((5 : Fin 8) : ℝ) / 8 = Real.pi / 4 + Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_four]
lemma octc6 : Real.cos (2 * Real.pi * ((6 : Fin 8) : ℝ) / 8) = 0 := by
  have harg : 2 * Real.pi * ((6 : Fin 8) : ℝ) / 8 = Real.pi / 2 + Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
lemma octs6 : Real.sin (2 * Real.pi * ((6 : Fin 8) : ℝ) / 8) = -1 := by
  have harg : 2 * Real.pi * ((6 : Fin 8) : ℝ) / 8 = Real.pi / 2 + Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
lemma octc7 : Real.cos (2 * Real.pi * ((7 : Fin 8) : ℝ) / 8) = √2 / 2 := by
  have harg : 2 * Real.pi * ((7 : Fin 8) : ℝ) / 8 = 2 * Real.pi - Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_four]
lemma octs7 : Real.sin (2 * Real.pi * ((7 : Fin 8) : ℝ) / 8) = -(√2 / 2) := by
  have harg : 2 * Real.pi * ((7 : Fin 8) : ℝ) / 8 = 2 * Real.pi - Real.pi / 4 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_four]

/-- A centre one inside every side of the octagon. -/
lemma oct_erode {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 8 s) (i : Fin 8) :
    c 0 * Real.cos (2 * Real.pi * i / 8) + c 1 * Real.sin (2 * Real.pi * i / 8) + 1
      ≤ s / (2 * Real.tan (Real.pi / 8)) := by
  have hunit : Real.cos (2 * Real.pi * i / 8) ^ 2 + Real.sin (2 * Real.pi * i / 8) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * Real.cos (2 * Real.pi * i / 8) + c 1 * Real.sin (2 * Real.pi * i / 8) + t
        ≤ s / (2 * Real.tan (Real.pi / 8)) := by
    intro t ht0 ht1
    have hmem : pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
        (c 1 + t * Real.sin (2 * Real.pi * i / 8)) ∈ (IsometryEquiv.addRight c) '' Circle 1 := by
      rw [image_circle_one]
      simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add]
      have hsq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
          (c 1 + t * Real.sin (2 * Real.pi * i / 8))) c ^ 2 = t ^ 2 := by
        rw [dist_sq_eq]
        simp
        nlinarith [hunit]
      have hnn : 0 ≤ dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
          (c 1 + t * Real.sin (2 * Real.pi * i / 8))) c := dist_nonneg
      have heq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
          (c 1 + t * Real.sin (2 * Real.pi * i / 8))) c = t := by
        have h1 : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
            (c 1 + t * Real.sin (2 * Real.pi * i / 8))) c
            = Real.sqrt (dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 8))
              (c 1 + t * Real.sin (2 * Real.pi * i / 8))) c ^ 2) := (Real.sqrt_sq hnn).symm
        rw [h1, hsq, Real.sqrt_sq ht0]
      rw [heq]
      exact ht1
    have hh := h hmem i
    simp only [RegularPolygon, Set.mem_ofPred_eq] at hh
    simp only [pt_zero, pt_one] at hh
    nlinarith [hunit, hh]
  have key2 : ∀ eps : ℝ, 0 < eps →
      c 0 * Real.cos (2 * Real.pi * i / 8) + c 1 * Real.sin (2 * Real.pi * i / 8) + 1
        ≤ s / (2 * Real.tan (Real.pi / 8)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  exact le_of_forall_pos_le_add key2

/-- The four linear forms of a centre, bounded by the inradius minus one. -/
lemma oct_forms {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 8 s) :
    |c 0| ≤ s * (√2 + 1) / 2 - 1 ∧
    |c 0 * (√2 / 2) + c 1 * (√2 / 2)| ≤ s * (√2 + 1) / 2 - 1 ∧
    |c 1| ≤ s * (√2 + 1) / 2 - 1 ∧
    |c 0 * (-(√2 / 2)) + c 1 * (√2 / 2)| ≤ s * (√2 + 1) / 2 - 1 := by
  have hs := oct_support s
  have k : ∀ i : Fin 8, c 0 * Real.cos (2 * Real.pi * i / 8)
      + c 1 * Real.sin (2 * Real.pi * i / 8) ≤ s * (√2 + 1) / 2 - 1 := by
    intro i
    have hh := oct_erode h i
    rw [hs] at hh
    linarith
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have k4 := k 4
  have k5 := k 5
  have k6 := k 6
  have k7 := k 7
  simp only [octc0, octs0] at k0
  simp only [octc1, octs1] at k1
  simp only [octc2, octs2] at k2
  simp only [octc3, octs3] at k3
  simp only [octc4, octs4] at k4
  simp only [octc5, octs5] at k5
  simp only [octc6, octs6] at k6
  simp only [octc7, octs7] at k7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- If one bound holds for each of two points, it holds for their difference, twice. -/
lemma diff_bound {p q M : ℝ} (hp : |p| ≤ M) (hq : |q| ≤ M) : |p - q| ≤ 2 * M := by
  rw [abs_le]
  constructor <;> have h1 := abs_le.mp hp <;> have h2 := abs_le.mp hq <;> linarith

/-! ### The lower bound -/

theorem cirinoct_2_lower :
    ((√2 - 1) * (2 + √(2 + √2))) ∈
      lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 8 s))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  set a : ℝ² := P.embeddings 0 0 with ha
  set b : ℝ² := P.embeddings 1 0 with hb
  have key0 : (IsometryEquiv.addRight a) '' Circle 1 ⊆ RegularPolygon 8 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 0
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have key1 : (IsometryEquiv.addRight b) '' Circle 1 ⊆ RegularPolygon 8 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 1
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have hA := oct_forms key0
  have hB := oct_forms key1
  set ρ : ℝ := s * (√2 + 1) / 2 - 1 with hρdef
  have hdx : |a 0 - b 0| ≤ 2 * ρ := diff_bound hA.1 hB.1
  have hdy : |a 1 - b 1| ≤ 2 * ρ := diff_bound hA.2.2.1 hB.2.2.1
  have hplus : |(a 0 - b 0) * (√2 / 2) + (a 1 - b 1) * (√2 / 2)| ≤ 2 * ρ := by
    have hX : |a 0 * (√2 / 2) + a 1 * (√2 / 2)
        - (b 0 * (√2 / 2) + b 1 * (√2 / 2))| ≤ 2 * ρ := diff_bound hA.2.1 hB.2.1
    convert hX using 1
    ring
  have hminus : |(a 0 - b 0) * (-(√2 / 2)) + (a 1 - b 1) * (√2 / 2)| ≤ 2 * ρ := by
    have hX : |a 0 * (-(√2 / 2)) + a 1 * (√2 / 2)
        - (b 0 * (-(√2 / 2)) + b 1 * (√2 / 2))| ≤ 2 * ρ := diff_bound hA.2.2.2 hB.2.2.2
    convert hX using 1
    ring
  have hρ0 : 0 ≤ ρ := by linarith [abs_nonneg (a 0), hA.1]
  have hbound : (a 0 - b 0)^2 + (a 1 - b 1)^2 ≤ (4 - 2*√2) * (2 * ρ)^2 :=
    oct_bound (dx := a 0 - b 0) (dy := a 1 - b 1) (M := 2 * ρ) (by linarith) hdx hdy hplus hminus
  have hsep := centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
  have hsep2 : 4 ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) ^ 2 := by
    nlinarith [hsep, dist_nonneg (x := (P.embeddings 0) 0) (y := (P.embeddings 1) 0)]
  rw [dist_sq_eq, ← ha, ← hb] at hsep2
  have h1 : (1:ℝ) ≤ (4 - 2*√2) * ρ^2 := by nlinarith [hsep2, hbound]
  have hk2 : (4 - 2*√2) * ((2 + √2)/4) = 1 := by nlinarith [r2sq]
  have hρ2 : (2 + √2)/4 ≤ ρ^2 := by
    have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (2+√2)/4 by positivity)
    nlinarith [this, hk2, r2sq]
  have hcsq : (√(2 + √2) / 2)^2 = (2 + √2)/4 := by
    rw [div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 + √2)]
    norm_num
  have hsqc : (√(2 + √2) / 2)^2 ≤ ρ^2 := by rw [hcsq]; exact hρ2
  have hc : √(2 + √2) / 2 ≤ ρ := by
    have h := sq_le_sq.mp hsqc
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg hρ0] at h
  have hsm : s = 2 * (ρ + 1) * (√2 - 1) := by
    have h2s : s * (√2 + 1) = 2 * (ρ + 1) := by
      rw [hρdef]; linarith
    have hkey3 : (√2 + 1) * (√2 - 1) = 1 := by nlinarith [r2sq]
    have h3 : s * ((√2 + 1) * (√2 - 1)) = 2 * (ρ + 1) * (√2 - 1) := by
      rw [← h2s]; ring
    rw [hkey3, mul_one] at h3
    linarith [h3]
  have hr2m : (0:ℝ) ≤ √2 - 1 := by linarith [r2gt]
  have hgr : 2 * (√(2 + √2) / 2 + 1) ≤ 2 * (ρ + 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hgr hr2m
  rw [hsm]
  nlinarith [hmul]

/-! ### The arrangement -/

/-- The two centres on the diagonal of the octagon, at the two vertices of the erosion. -/
noncomputable def oct2 (i : Fin 2) : ℝ² :=
  match i with
  | 0 => pt (-(√(2 + √2) / 2)) (-((√2 - 1) * (√(2 + √2) / 2)))
  | 1 => pt (√(2 + √2) / 2) ((√2 - 1) * (√(2 + √2) / 2))

lemma oct2_sep (i j : Fin 2) (hij : i ≠ j) : 2 ≤ dist (oct2 i) (oct2 j) := by
  have hcsq : (√(2 + √2))^2 = 2 + √2 := Real.sq_sqrt (by positivity)
  have hsq : dist (oct2 i) (oct2 j) ^ 2 = 4 := by
    rw [dist_sq_eq]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [oct2]; nlinarith [r2sq, hcsq])
  nlinarith [hsq, dist_nonneg (x := oct2 i) (y := oct2 j),
    sq_nonneg (dist (oct2 i) (oct2 j) - 2)]

/-- A centre whose four linear forms are at most the inradius minus one has its unit disk inside
the octagon. -/
lemma disk_in_oct {s : ℝ} {c : ℝ²}
    (h0 : |c 0| ≤ s * (√2 + 1) / 2 - 1)
    (h1 : |c 0 * (√2 / 2) + c 1 * (√2 / 2)| ≤ s * (√2 + 1) / 2 - 1)
    (h2 : |c 1| ≤ s * (√2 + 1) / 2 - 1)
    (h3 : |c 0 * (-(√2 / 2)) + c 1 * (√2 / 2)| ≤ s * (√2 + 1) / 2 - 1) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ RegularPolygon 8 s := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  intro i
  simp only [RegularPolygon, Set.mem_ofPred_eq]
  have hs : s / (2 * Real.tan (Real.pi / (8 : ℕ))) = s * (√2 + 1) / 2 := by
    simpa using oct_support s
  rw [hs]
  have hunit : Real.cos (2 * Real.pi * i / 8) ^ 2 + Real.sin (2 * Real.pi * i / 8) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs : (q 0 - c 0) * Real.cos (2 * Real.pi * i / 8)
      + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 8) ≤ dist q c := by
    have hsq : ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 8)
        + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 8)) ^ 2 ≤ dist q c ^ 2 := by
      rw [dist_sq_eq]
      nlinarith [hunit, sq_nonneg ((q 0 - c 0) * Real.sin (2 * Real.pi * i / 8)
        - (q 1 - c 1) * Real.cos (2 * Real.pi * i / 8))]
    nlinarith [hsq, dist_nonneg (x := q) (y := c),
      sq_nonneg (dist q c - ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 8)
        + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 8)))]
  have hbase : c 0 * Real.cos (2 * Real.pi * i / 8) + c 1 * Real.sin (2 * Real.pi * i / 8)
      ≤ s * (√2 + 1) / 2 - 1 := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      fin_cases i <;> simp
    have b0 := abs_le.mp h0
    have b1 := abs_le.mp h1
    have b2 := abs_le.mp h2
    have b3 := abs_le.mp h3
    rcases hi with h | h | h | h | h | h | h | h
    · rw [h, octc0, octs0]; simpa using b0.2
    · rw [h, octc1, octs1]; linarith [b1.2]
    · rw [h, octc2, octs2]; linarith [b2.2]
    · rw [h, octc3, octs3]; linarith [b3.2]
    · rw [h, octc4, octs4]; linarith [b0.1]
    · rw [h, octc5, octs5]; linarith [b1.1]
    · rw [h, octc6, octs6]; linarith [b2.1]
    · rw [h, octc7, octs7]; linarith [b3.1]
  have hsplit : q 0 * Real.cos (2 * Real.pi * i / 8) + q 1 * Real.sin (2 * Real.pi * i / 8)
      = (c 0 * Real.cos (2 * Real.pi * i / 8) + c 1 * Real.sin (2 * Real.pi * i / 8))
        + ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 8)
          + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 8)) := by ring
  linarith [hcs, hbase, hq, hsplit]

/-- The value of the octagon case, with the inradius minus one written as `√(2 + √2) / 2`. -/
lemma oct_val : (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) / 2 - 1 = √(2 + √2) / 2 := by
  have hcsq : (√(2 + √2))^2 = 2 + √2 := Real.sq_sqrt (by positivity)
  have hkey3 : (√2 - 1) * (√2 + 1) = 1 := by nlinarith [r2sq]
  have h : (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) = 2 + √(2 + √2) := by
    calc (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1)
        = ((√2 - 1) * (√2 + 1)) * (2 + √(2 + √2)) := by ring
      _ = 1 * (2 + √(2 + √2)) := by rw [hkey3]
      _ = 2 + √(2 + √2) := by ring
  rw [h]
  linarith

lemma oct2_in (i : Fin 2) :
    |(oct2 i) 0| ≤ (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) / 2 - 1 ∧
    |(oct2 i) 0 * (√2 / 2) + (oct2 i) 1 * (√2 / 2)|
      ≤ (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) / 2 - 1 ∧
    |(oct2 i) 1| ≤ (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) / 2 - 1 ∧
    |(oct2 i) 0 * (-(√2 / 2)) + (oct2 i) 1 * (√2 / 2)|
      ≤ (√2 - 1) * (2 + √(2 + √2)) * (√2 + 1) / 2 - 1 := by
  have hcsq : (√(2 + √2))^2 = 2 + √2 := Real.sq_sqrt (by positivity)
  rw [oct_val]
  fin_cases i <;>
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
      abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [oct2, pt_zero, pt_one] <;> nlinarith [r2sq, r2pos, hcsq, Real.sqrt_nonneg (2 + √2)]

theorem cirinoct_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 8 s))} ((√2 - 1) * (2 + √(2 + √2))) := by
  constructor
  · refine ⟨⟨fun i => IsometryEquiv.addRight (oct2 i), ?_, ?_⟩⟩
    · intro i j hij
      exact shift_disjoint (oct2_sep i j hij)
    · intro i
      exact disk_in_oct (oct2_in i).1 (oct2_in i).2.1 (oct2_in i).2.2.1 (oct2_in i).2.2.2
  · exact cirinoct_2_lower

end

end SquarePacking
