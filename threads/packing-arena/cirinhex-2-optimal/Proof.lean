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



lemma hex_bound {dx dy h : ℝ} (h3 : (√3:ℝ)^2 = 3)
    (ha : dx ≤ h) (ha' : -dx ≤ h)
    (hb : dx / 2 + √3 / 2 * dy ≤ h) (hb' : -(dx / 2 + √3 / 2 * dy) ≤ h)
    (hc : -dx / 2 + √3 / 2 * dy ≤ h) (hc' : -(-dx / 2 + √3 / 2 * dy) ≤ h)
    (h0 : 0 ≤ h) : dx ^ 2 + dy ^ 2 ≤ 4 / 3 * h ^ 2 := by
  by_cases hdy : 0 ≤ dy
  · by_cases hdx : 0 ≤ dx
    · by_cases hsec : 3 * dy ^ 2 ≤ dx ^ 2
      · nlinarith [ha, ha', h3, hsec, hdx, hdy, h0]
      · have hsec' : dx ^ 2 < 3 * dy ^ 2 := lt_of_not_ge hsec
        nlinarith [hb, hb', h3, hsec', hdx, hdy, h0,
          sq_nonneg (dx / 2 + √3 / 2 * dy)]
    · have hdx' : dx < 0 := lt_of_not_ge hdx
      by_cases hsec : 3 * dy ^ 2 ≤ dx ^ 2
      · nlinarith [ha, ha', h3, hsec, h0]
      · have hsec' : dx ^ 2 < 3 * dy ^ 2 := lt_of_not_ge hsec
        nlinarith [hc, hc', h3, hsec', hdy, hdx', h0,
          sq_nonneg (-dx / 2 + √3 / 2 * dy)]
  · have hdy' : dy < 0 := lt_of_not_ge hdy
    by_cases hdx : 0 ≤ dx
    · by_cases hsec : 3 * dy ^ 2 ≤ dx ^ 2
      · nlinarith [ha, ha', h3, hsec, hdx, h0]
      · have hsec' : dx ^ 2 < 3 * dy ^ 2 := lt_of_not_ge hsec
        nlinarith [hc, hc', h3, hsec', hdy', hdx, h0,
          sq_nonneg (-dx / 2 + √3 / 2 * dy)]
    · have hdx' : dx < 0 := lt_of_not_ge hdx
      by_cases hsec : 3 * dy ^ 2 ≤ dx ^ 2
      · nlinarith [ha, ha', h3, hsec, h0]
      · have hsec' : dx ^ 2 < 3 * dy ^ 2 := lt_of_not_ge hsec
        nlinarith [hb, hb', h3, hsec', hdy', hdx', h0,
          sq_nonneg (dx / 2 + √3 / 2 * dy)]

/-! ### The six sides of the regular hexagon -/

lemma hex_support (s : ℝ) : s / (2 * Real.tan (Real.pi / 6)) = s * √3 / 2 := by
  rw [Real.tan_pi_div_six]
  have hpos : (√3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp

lemma r3sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma r3pos : (0:ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)

lemma hexc0 : Real.cos (2 * Real.pi * ((0 : Fin 6) : ℝ) / 6) = 1 := by
  have harg : 2 * Real.pi * ((0 : Fin 6) : ℝ) / 6 = 0 := by norm_num
  rw [harg, Real.cos_zero]
lemma hexs0 : Real.sin (2 * Real.pi * ((0 : Fin 6) : ℝ) / 6) = 0 := by
  have harg : 2 * Real.pi * ((0 : Fin 6) : ℝ) / 6 = 0 := by norm_num
  rw [harg, Real.sin_zero]
lemma hexc1 : Real.cos (2 * Real.pi * ((1 : Fin 6) : ℝ) / 6) = 1 / 2 := by
  have harg : 2 * Real.pi * ((1 : Fin 6) : ℝ) / 6 = Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_div_three]
lemma hexs1 : Real.sin (2 * Real.pi * ((1 : Fin 6) : ℝ) / 6) = √3 / 2 := by
  have harg : 2 * Real.pi * ((1 : Fin 6) : ℝ) / 6 = Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_div_three]
lemma hexc2 : Real.cos (2 * Real.pi * ((2 : Fin 6) : ℝ) / 6) = -(1 / 2) := by
  have harg : 2 * Real.pi * ((2 : Fin 6) : ℝ) / 6 = Real.pi - Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
lemma hexs2 : Real.sin (2 * Real.pi * ((2 : Fin 6) : ℝ) / 6) = √3 / 2 := by
  have harg : 2 * Real.pi * ((2 : Fin 6) : ℝ) / 6 = Real.pi - Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
lemma hexc3 : Real.cos (2 * Real.pi * ((3 : Fin 6) : ℝ) / 6) = -1 := by
  have harg : 2 * Real.pi * ((3 : Fin 6) : ℝ) / 6 = Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi]
lemma hexs3 : Real.sin (2 * Real.pi * ((3 : Fin 6) : ℝ) / 6) = 0 := by
  have harg : 2 * Real.pi * ((3 : Fin 6) : ℝ) / 6 = Real.pi := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi]
lemma hexc4 : Real.cos (2 * Real.pi * ((4 : Fin 6) : ℝ) / 6) = -(1 / 2) := by
  have harg : 2 * Real.pi * ((4 : Fin 6) : ℝ) / 6 = Real.pi - (-(Real.pi / 3)) := by
    norm_num
    ring_nf
  rw [harg, Real.cos_pi_sub, Real.cos_neg, Real.cos_pi_div_three]
lemma hexs4 : Real.sin (2 * Real.pi * ((4 : Fin 6) : ℝ) / 6) = -(√3 / 2) := by
  have harg : 2 * Real.pi * ((4 : Fin 6) : ℝ) / 6 = Real.pi - (-(Real.pi / 3)) := by
    norm_num
    ring_nf
  rw [harg, Real.sin_pi_sub, Real.sin_neg, Real.sin_pi_div_three]
lemma hexc5 : Real.cos (2 * Real.pi * ((5 : Fin 6) : ℝ) / 6) = 1 / 2 := by
  have harg : 2 * Real.pi * ((5 : Fin 6) : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_three]
lemma hexs5 : Real.sin (2 * Real.pi * ((5 : Fin 6) : ℝ) / 6) = -(√3 / 2) := by
  have harg : 2 * Real.pi * ((5 : Fin 6) : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 := by
    norm_num
    ring_nf
  rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_three]

/-- A centre one inside every side of the hexagon. -/
lemma hex_erode {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 6 s) (i : Fin 6) :
    c 0 * Real.cos (2 * Real.pi * i / 6) + c 1 * Real.sin (2 * Real.pi * i / 6) + 1
      ≤ s / (2 * Real.tan (Real.pi / 6)) := by
  have hunit : Real.cos (2 * Real.pi * i / 6) ^ 2 + Real.sin (2 * Real.pi * i / 6) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * Real.cos (2 * Real.pi * i / 6) + c 1 * Real.sin (2 * Real.pi * i / 6) + t
        ≤ s / (2 * Real.tan (Real.pi / 6)) := by
    intro t ht0 ht1
    have hmem : pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
        (c 1 + t * Real.sin (2 * Real.pi * i / 6)) ∈ (IsometryEquiv.addRight c) '' Circle 1 := by
      rw [image_circle_one]
      simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add]
      have hsq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
          (c 1 + t * Real.sin (2 * Real.pi * i / 6))) c ^ 2 = t ^ 2 := by
        rw [dist_sq_eq]
        simp
        nlinarith [hunit]
      have hnn : 0 ≤ dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
          (c 1 + t * Real.sin (2 * Real.pi * i / 6))) c := dist_nonneg
      have heq : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
          (c 1 + t * Real.sin (2 * Real.pi * i / 6))) c = t := by
        have h1 : dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
            (c 1 + t * Real.sin (2 * Real.pi * i / 6))) c
            = Real.sqrt (dist (pt (c 0 + t * Real.cos (2 * Real.pi * i / 6))
              (c 1 + t * Real.sin (2 * Real.pi * i / 6))) c ^ 2) := (Real.sqrt_sq hnn).symm
        rw [h1, hsq, Real.sqrt_sq ht0]
      rw [heq]
      exact ht1
    have hh := h hmem i
    simp only [RegularPolygon, Set.mem_ofPred_eq] at hh
    simp only [pt_zero, pt_one] at hh
    nlinarith [hunit, hh]
  have key2 : ∀ eps : ℝ, 0 < eps →
      c 0 * Real.cos (2 * Real.pi * i / 6) + c 1 * Real.sin (2 * Real.pi * i / 6) + 1
        ≤ s / (2 * Real.tan (Real.pi / 6)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  exact le_of_forall_pos_le_add key2

/-- The six inequalities, one from each side, with the margin of one taken off. -/
lemma hex_six {s : ℝ} {c : ℝ²}
    (h : (IsometryEquiv.addRight c) '' Circle 1 ⊆ RegularPolygon 6 s) :
    c 0 ≤ s * √3 / 2 - 1 ∧ -c 0 ≤ s * √3 / 2 - 1 ∧
    (c 0 / 2 + √3 / 2 * c 1 ≤ s * √3 / 2 - 1) ∧
    (-(c 0 / 2 + √3 / 2 * c 1) ≤ s * √3 / 2 - 1) ∧
    (-c 0 / 2 + √3 / 2 * c 1 ≤ s * √3 / 2 - 1) ∧
    (-(-c 0 / 2 + √3 / 2 * c 1) ≤ s * √3 / 2 - 1) := by
  have hs := hex_support s
  have k : ∀ i : Fin 6, c 0 * Real.cos (2 * Real.pi * i / 6)
      + c 1 * Real.sin (2 * Real.pi * i / 6) ≤ s * √3 / 2 - 1 := by
    intro i
    have hh := hex_erode h i
    rw [hs] at hh
    linarith
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have k4 := k 4
  have k5 := k 5
  simp only [hexc0, hexs0] at k0
  simp only [hexc1, hexs1] at k1
  simp only [hexc2, hexs2] at k2
  simp only [hexc3, hexs3] at k3
  simp only [hexc4, hexs4] at k4
  simp only [hexc5, hexs5] at k5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### The lower bound -/

theorem cirinhex_2_lower :
    (1 + 2 / √3) ∈
      lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 6 s))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  set a : ℝ² := P.embeddings 0 0 with ha
  set b : ℝ² := P.embeddings 1 0 with hb
  have key0 : (IsometryEquiv.addRight a) '' Circle 1 ⊆ RegularPolygon 6 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 0
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have key1 : (IsometryEquiv.addRight b) '' Circle 1 ⊆ RegularPolygon 6 s := by
    intro q hq
    rw [image_circle_one] at hq
    have hsub := P.inside 1
    rw [image_circle_one] at hsub
    refine hsub ?_
    simpa using hq
  have h0 := hex_six key0
  have h1 := hex_six key1
  have hsep := centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
  have hsep2 : 4 ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) ^ 2 := by
    nlinarith [hsep, dist_nonneg (x := (P.embeddings 0) 0) (y := (P.embeddings 1) 0)]
  rw [dist_sq_eq, ← ha, ← hb] at hsep2
  have hb6 := hex_bound (dx := a 0 - b 0) (dy := a 1 - b 1) (h := 2 * (s * √3 / 2 - 1)) r3sq
    (by linarith [h0.1, h1.2.1]) (by linarith [h0.2.1, h1.1])
    (by linarith [h0.2.2.1, h1.2.2.2.1]) (by linarith [h0.2.2.2.1, h1.2.2.1])
    (by linarith [h0.2.2.2.2.1, h1.2.2.2.2.2]) (by linarith [h0.2.2.2.2.2, h1.2.2.2.2.1])
    (by linarith [h0.1, h0.2.1, h1.1, h1.2.1])
  have hX0 : 0 ≤ s * √3 / 2 - 1 := by linarith [h0.1, h0.2.1, h1.1, h1.2.1]
  have hX2 : (3:ℝ) / 4 ≤ (s * √3 / 2 - 1) ^ 2 := by nlinarith [hsep2, hb6, r3sq, r3pos]
  have hX : √3 / 2 ≤ s * √3 / 2 - 1 := by
    nlinarith [hX0, hX2, r3sq, r3pos, sq_nonneg (s * √3 / 2 - 1 - √3 / 2)]
  rw [show (1 + 2 / √3 : ℝ) = (√3 + 2) / √3 by field_simp]
  rw [div_le_iff₀ r3pos]
  nlinarith [hX, r3sq]

/-! ### The arrangement -/

/-- A point whose three linear forms are at most `s sqrt 3 / 2 - 1` in modulus has its unit disk
inside the hexagon. -/
lemma disk_in_hex {s : ℝ} {c : ℝ²}
    (h1 : |c 0| ≤ s * √3 / 2 - 1)
    (h2 : |c 0 / 2 + √3 / 2 * c 1| ≤ s * √3 / 2 - 1)
    (h3 : |-c 0 / 2 + √3 / 2 * c 1| ≤ s * √3 / 2 - 1) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ RegularPolygon 6 s := by
  have hs := hex_support s
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  intro i
  simp only [RegularPolygon, Set.mem_ofPred_eq]
  rw [show (↑(6 : ℕ) : ℝ) = 6 by norm_num]
  rw [Real.tan_pi_div_six]
  rw [show s / (2 * (1 / √3)) = s * √3 / 2 by field_simp]
  have hunit : Real.cos (2 * Real.pi * i / 6) ^ 2 + Real.sin (2 * Real.pi * i / 6) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs : (q 0 - c 0) * Real.cos (2 * Real.pi * i / 6)
      + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 6) ≤ dist q c := by
    have hsq : ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 6)
        + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 6)) ^ 2 ≤ dist q c ^ 2 := by
      rw [dist_sq_eq]
      nlinarith [hunit, sq_nonneg ((q 0 - c 0) * Real.sin (2 * Real.pi * i / 6)
        - (q 1 - c 1) * Real.cos (2 * Real.pi * i / 6))]
    nlinarith [hsq, dist_nonneg (x := q) (y := c),
      sq_nonneg (dist q c - ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 6)
        + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 6)))]
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  have hb3 := abs_le.mp h3
  have hbase : c 0 * Real.cos (2 * Real.pi * i / 6) + c 1 * Real.sin (2 * Real.pi * i / 6)
      ≤ s * √3 / 2 - 1 := by
    have hb1' := hb1
    have hb2' := hb2
    have hb3' := hb3
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
      fin_cases i <;> simp
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5
    · rw [h0, hexc0, hexs0]
      simpa using hb1'.2
    · rw [h1, hexc1, hexs1]
      have := hb2'.2
      linarith
    · rw [h2, hexc2, hexs2]
      have := hb3'.2
      linarith
    · rw [h3, hexc3, hexs3]
      have := hb1'.1
      linarith
    · rw [h4, hexc4, hexs4]
      have := hb3'.1
      linarith
    · rw [h5, hexc5, hexs5]
      have := hb2'.1
      linarith
  have hsplit : q 0 * Real.cos (2 * Real.pi * i / 6) + q 1 * Real.sin (2 * Real.pi * i / 6)
      = (c 0 * Real.cos (2 * Real.pi * i / 6) + c 1 * Real.sin (2 * Real.pi * i / 6))
        + ((q 0 - c 0) * Real.cos (2 * Real.pi * i / 6)
          + (q 1 - c 1) * Real.sin (2 * Real.pi * i / 6)) := by ring
  linarith [hcs, hbase, hq, hsplit]

/-- the two centres, on the line through a vertex of the arena's hexagon -/
noncomputable def tri2hex (i : Fin 2) : ℝ² :=
  match i with
  | 0 => pt (-(√3 / 2)) (-(1 / 2))
  | 1 => pt (√3 / 2) (1 / 2)

lemma tri2hex_sep (i j : Fin 2) (hij : i ≠ j) : 2 ≤ dist (tri2hex i) (tri2hex j) := by
  have hsq : dist (tri2hex i) (tri2hex j) ^ 2 = 4 := by
    rw [dist_sq_eq]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [tri2hex]; nlinarith [r3sq])
  have hnn : (0:ℝ) ≤ dist (tri2hex i) (tri2hex j) := dist_nonneg
  nlinarith [hsq, hnn, sq_nonneg (dist (tri2hex i) (tri2hex j) - 2)]

lemma tri2hex_in (i : Fin 2) :
    |(tri2hex i) 0| ≤ (1 + 2 / √3) * √3 / 2 - 1 ∧
    |(tri2hex i) 0 / 2 + √3 / 2 * (tri2hex i) 1| ≤ (1 + 2 / √3) * √3 / 2 - 1 ∧
    |-(tri2hex i) 0 / 2 + √3 / 2 * (tri2hex i) 1| ≤ (1 + 2 / √3) * √3 / 2 - 1 := by
  have hexp : (1 + 2 / √3) * √3 / 2 - 1 = √3 / 2 := by
    field_simp
    ring
  rw [hexp]
  fin_cases i <;>
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [tri2hex, pt_zero, pt_one] <;> nlinarith [r3sq, r3pos]

theorem cirinhex_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 6 s))} (1 + 2 / √3) := by
  constructor
  · refine ⟨⟨fun i => IsometryEquiv.addRight (tri2hex i), ?_, ?_⟩⟩
    · intro i j hij
      exact shift_disjoint (tri2hex_sep i j hij)
    · intro i
      exact disk_in_hex (tri2hex_in i).1 (tri2hex_in i).2.1 (tri2hex_in i).2.2
  · exact cirinhex_2_lower


