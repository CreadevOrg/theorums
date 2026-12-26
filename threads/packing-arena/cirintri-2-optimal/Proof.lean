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

/-- The regular polygon with `k` sides of length `side`, without its border: the points
that are, in the direction of each side, closer to the centre than that side. -/
def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}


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


/-! ## The triangle

`RegularPolygon 3 s` is the equilateral triangle of side `s` about the origin: the points
`p` with `p·n < r` for the three outward normals `n` at `0`, `2π/3`, `4π/3`, where
`r = s / (2 tan (π/3))` is the inradius. -/

/-- If the open unit disk about `q` lies in the half-plane `p·n < r` for the unit normal `(a,b)`,
then `q` is at least one from that line. -/
lemma margin_of_mem {r a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {q : ℝ²}
    (h : ∀ p : ℝ², dist p q < 1 → p 0 * a + p 1 * b < r) :
    q 0 * a + q 1 * b + 1 ≤ r := by
  set nv : ℝ² := EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) b
    with hnv
  have hn0 : nv 0 = a := by simp [hnv, PiLp.add_apply]
  have hn1 : nv 1 = b := by simp [hnv, PiLp.add_apply]
  have hnv1 : ‖nv‖ = 1 := by
    have h1 := norm_sq_eq_coords nv
    rw [hn0, hn1] at h1
    nlinarith [norm_nonneg nv]
  have hab' : a * a + b * b = 1 := by nlinarith
  by_contra hc
  push Not at hc
  rcases lt_or_ge (q 0 * a + q 1 * b) r with hlt | hge
  · set t : ℝ := (r - (q 0 * a + q 1 * b) + 1) / 2 with ht
    have ht0 : 0 < t := by rw [ht]; linarith
    have ht1 : t < 1 := by rw [ht]; linarith
    have hdist : dist (q + t • nv) q < 1 := by
      rw [dist_eq_norm, show q + t • nv - q = t • nv from by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, hnv1, mul_one]
      exact ht1
    have hv := h (q + t • nv) hdist
    have hc0 : (q + t • nv) 0 = q 0 + t * a := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn0]
    have hc1 : (q + t • nv) 1 = q 1 + t * b := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn1]
    rw [hc0, hc1] at hv
    nlinarith [hv, hab']
  · have hq : dist q q < 1 := by simp
    have := h q hq
    linarith

/-- Conversely, a margin of one puts the open unit disk in the half-plane. -/
lemma mem_of_margin {r a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {q : ℝ²}
    (h : q 0 * a + q 1 * b + 1 ≤ r) :
    ∀ p : ℝ², dist p q < 1 → p 0 * a + p 1 * b < r := by
  intro p hp
  have hds : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := dist_sq_eq p q
  have hcs : (p 0 - q 0) * a + (p 1 - q 1) * b ≤ dist p q := by
    have h1 : ((p 0 - q 0) * a + (p 1 - q 1) * b) ^ 2
        ≤ ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg ((p 0 - q 0) * b - (p 1 - q 1) * a)]
    rw [hab, mul_one, ← hds] at h1
    nlinarith [abs_nonneg ((p 0 - q 0) * a + (p 1 - q 1) * b),
      sq_abs ((p 0 - q 0) * a + (p 1 - q 1) * b), (dist_nonneg : (0:ℝ) ≤ dist p q)]
  have hsplit : p 0 * a + p 1 * b
      = (q 0 * a + q 1 * b) + ((p 0 - q 0) * a + (p 1 - q 1) * b) := by ring
  rw [hsplit]
  linarith

set_option maxHeartbeats 1000000 in
/-- The arithmetic: two centres at least two apart, each at least one from the three sides. -/
lemma tri_arith {s x₁ y₁ x₂ y₂ : ℝ}
    (h0 : x₁ ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (h1 : -(x₁) / 2 + √3 * y₁ / 2 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (h2 : -(x₁) / 2 - √3 * y₁ / 2 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (k0 : x₂ ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (k1 : -(x₂) / 2 + √3 * y₂ / 2 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (k2 : -(x₂) / 2 - √3 * y₂ / 2 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1)
    (hd : 4 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    2 + 2 * √3 ≤ s := by
  set ρ : ℝ := s / (2 * Real.tan (Real.pi / 3)) - 1 with hρ
  have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
  have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- each of the three linear forms is at most ρ, and they sum to zero
  have hsum1 : x₁ + (-(x₁) / 2 + √3 * y₁ / 2) + (-(x₁) / 2 - √3 * y₁ / 2) = 0 := by ring
  have hsum2 : x₂ + (-(x₂) / 2 + √3 * y₂ / 2) + (-(x₂) / 2 - √3 * y₂ / 2) = 0 := by ring
  -- so each lies in [-2ρ, ρ]
  have hρ0 : 0 ≤ ρ := by linarith
  set d₀ : ℝ := x₁ - x₂ with hd₀
  set d₁ : ℝ := (-(x₁) / 2 + √3 * y₁ / 2) - (-(x₂) / 2 + √3 * y₂ / 2) with hd₁
  set d₂ : ℝ := (-(x₁) / 2 - √3 * y₁ / 2) - (-(x₂) / 2 - √3 * y₂ / 2) with hd₂
  have hdsum : d₀ + d₁ + d₂ = 0 := by rw [hd₀, hd₁, hd₂]; ring
  have b0 : |d₀| ≤ 3 * ρ := by
    rw [abs_le]; constructor <;> rw [hd₀] <;> linarith
  have b1 : |d₁| ≤ 3 * ρ := by
    rw [abs_le]; constructor <;> rw [hd₁] <;> linarith
  have b2 : |d₂| ≤ 3 * ρ := by
    rw [abs_le]; constructor <;> rw [hd₂] <;> linarith
  -- the plane identity: |p - q|² = (2/3) Σ dᵢ²
  have hid : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 2 / 3 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
    rw [hd₀, hd₁, hd₂]
    field_simp
    nlinarith [hsq3]
  -- and the sum of squares is at most 18ρ²
  have hmax : d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 ≤ 18 * ρ ^ 2 := by
    have e2 : d₂ = -(d₀ + d₁) := by linarith
    rw [e2]
    nlinarith [sq_nonneg (d₀ - 3 * ρ), sq_nonneg (d₀ + 3 * ρ), sq_nonneg (d₁ - 3 * ρ),
      sq_nonneg (d₁ + 3 * ρ), sq_nonneg (d₀ - d₁), sq_nonneg (d₀ + d₁ - 3 * ρ),
      sq_nonneg (d₀ + d₁ + 3 * ρ)]
  have hρlow : 1 / √3 ≤ ρ := by
    rw [hid] at hd
    have h2 : (4:ℝ) ≤ 2 / 3 * (18 * ρ ^ 2) := by nlinarith only [hd, hmax]
    have hcase : (1:ℝ) / 3 ≤ ρ ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity : (0:ℝ) < √3)]
    nlinarith only [hcase, hρ0, hsq3, Real.sqrt_nonneg 3, sq_nonneg (ρ * √3 - 1),
      mul_nonneg hρ0 (Real.sqrt_nonneg 3)]
  rw [hρ] at hρlow
  have hpos : (0:ℝ) < 2 * √3 := by positivity
  have heq : s = 2 * √3 * (ρ + 1) := by
    rw [hρ, htan]
    field_simp
    ring
  rw [heq]
  nlinarith

/-- a vector whose squared coordinates sum to one has norm one -/
lemma norm_one_of_sq {n : ℝ²} (h : n 0 ^ 2 + n 1 ^ 2 = 1) : ‖n‖ = 1 := by
  have h1 := norm_sq_eq_coords n
  nlinarith [norm_nonneg n]

/-- the three trig values of the polygon -/
lemma cos_two_pi_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_two_pi_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_four_pi_three : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
  have h : 2 * Real.pi * 2 / 3 = Real.pi + Real.pi / 3 := by ring
  rw [h, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  norm_num

lemma sin_four_pi_three : Real.sin (2 * Real.pi * 2 / 3) = -√3 / 2 := by
  have h : 2 * Real.pi * 2 / 3 = Real.pi + Real.pi / 3 := by ring
  rw [h, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
  ring

set_option maxHeartbeats 1000000 in
/-- the three margins of a centre, from the containment -/
lemma tri_margins {s : ℝ} {φ : ℝ² ≃ᵢ ℝ²}
    (h : φ '' Circle 1 ⊆ RegularPolygon 3 s) :
    (φ 0) 0 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1 ∧
    (-((φ 0) 0) / 2 + √3 * (φ 0) 1 / 2) ≤ s / (2 * Real.tan (Real.pi / 3)) - 1 ∧
    (-((φ 0) 0) / 2 - √3 * (φ 0) 1 / 2) ≤ s / (2 * Real.tan (Real.pi / 3)) - 1 := by
  have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
  set r : ℝ := s / (2 * √3) with hr
  have key : ∀ p : ℝ², dist p (φ 0) < 1 → p ∈ RegularPolygon 3 s := by
    intro p hp
    exact h (by rw [image_circle_one]; exact hp)
  have hb0 : ∀ p : ℝ², dist p (φ 0) < 1 → p 0 < r := by
    intro p hp
    have h2 := key p hp (0 : Fin 3)
    simp [htan] at h2
    linarith
  have hb1 : ∀ p : ℝ², dist p (φ 0) < 1 → -(p 0) / 2 + √3 * p 1 / 2 < r := by
    intro p hp
    have h2 := key p hp (1 : Fin 3)
    simp [htan, cos_two_pi_three, sin_two_pi_three] at h2
    linarith
  have hb2 : ∀ p : ℝ², dist p (φ 0) < 1 → -(p 0) / 2 - √3 * p 1 / 2 < r := by
    intro p hp
    have h2 := key p hp (2 : Fin 3)
    simp [htan, cos_four_pi_three, sin_four_pi_three] at h2
    linarith
  have m0 : (φ 0) 0 + 1 ≤ r := by
    have := margin_of_mem (r := r) (a := 1) (b := 0) (by norm_num) (q := φ 0) (by
      intro p hp
      have := hb0 p hp
      linarith)
    simpa using this
  have m1 : (-((φ 0) 0) / 2 + √3 * (φ 0) 1 / 2) + 1 ≤ r := by
    have := margin_of_mem (r := r) (a := -1/2) (b := √3/2) (by
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith) (q := φ 0) (by
      intro p hp
      have := hb1 p hp
      linarith)
    linarith
  have m2 : (-((φ 0) 0) / 2 - √3 * (φ 0) 1 / 2) + 1 ≤ r := by
    have := margin_of_mem (r := r) (a := -1/2) (b := -√3/2) (by
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith) (q := φ 0) (by
      intro p hp
      have := hb2 p hp
      linarith)
    linarith
  rw [hr] at m0 m1 m2
  refine ⟨?_, ?_, ?_⟩ <;> rw [htan] <;> linarith

set_option maxHeartbeats 1000000 in
/-- five circles in an equilateral triangle: the side is at least `2 + 2√3` -/
lemma tri_lower {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (P : Packing n (Circle 1) (RegularPolygon 3 s)) : 2 + 2 * √3 ≤ s := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [hi0, hi1] at this
  have hd : 2 ≤ dist (P.embeddings i0 0) (P.embeddings i1 0) :=
    centres_apart (P.disjoint hne)
  have m0 := tri_margins (P.inside i0)
  have m1 := tri_margins (P.inside i1)
  have hd2 : 4 ≤ ((P.embeddings i0 0) 0 - (P.embeddings i1 0) 0) ^ 2
      + ((P.embeddings i0 0) 1 - (P.embeddings i1 0) 1) ^ 2 := by
    have hs := dist_sq_eq (P.embeddings i0 0) (P.embeddings i1 0)
    nlinarith [hd, (dist_nonneg : (0:ℝ) ≤ dist (P.embeddings i0 0) (P.embeddings i1 0))]
  exact tri_arith m0.1 m0.2.1 m0.2.2 m1.1 m1.2.1 m1.2.2 hd2

/-! ## The arrangement: two or three centres at the vertices of the inner triangle

With `s = 2 + 2√3` the inradius is `1 + 1/√3` and the inner triangle (one from each side) has
side `2` and vertices at `(-2√3/3, 0)`, `(√3/3, 1)`, `(√3/3, -1)`. -/

/-- a centre whose three margins are at least one puts its disk in the triangle of side `2 + 2√3` -/
lemma tri_inside {q : ℝ²}
    (h0 : q 0 + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3)))
    (h1 : -(q 0) / 2 + √3 * q 1 / 2 + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3)))
    (h2 : -(q 0) / 2 - √3 * q 1 / 2 + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3))) :
    IsometryEquiv.addRight q '' Circle 1 ⊆ RegularPolygon 3 (2 + 2 * √3) := by
  have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  intro p hp
  rw [image_circle_one] at hp
  have hq : (IsometryEquiv.addRight q) 0 = q := by simp
  rw [hq] at hp
  have m0 := mem_of_margin (a := 1) (b := 0) (by norm_num) (q := q)
    (by nlinarith : q 0 * 1 + q 1 * 0 + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3))) p hp
  have m1 := mem_of_margin (a := -1/2) (b := √3/2) (by nlinarith) (q := q)
    (by nlinarith : q 0 * (-1/2) + q 1 * (√3/2) + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3))) p hp
  have m2 := mem_of_margin (a := -1/2) (b := -√3/2) (by nlinarith) (q := q)
    (by nlinarith : q 0 * (-1/2) + q 1 * (-√3/2) + 1 ≤ (2 + 2 * √3) / (2 * Real.tan (Real.pi / 3))) p hp
  intro j
  fin_cases j
  · simp [htan] at m0 ⊢
    linarith
  · simp [htan, cos_two_pi_three, sin_two_pi_three] at m1 ⊢
    linarith
  · simp [htan, cos_four_pi_three, sin_four_pi_three] at m2 ⊢
    linarith

/-- the three vertices of the inner triangle, in coordinates polynomial in `√3` -/
noncomputable def triA : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (-2 * √3 / 3) + EuclideanSpace.single (1 : Fin 2) 0
noncomputable def triB : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (√3 / 3) + EuclideanSpace.single (1 : Fin 2) 1
noncomputable def triC : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (√3 / 3) + EuclideanSpace.single (1 : Fin 2) (-1)

lemma triA_coord : triA 0 = -2 * √3 / 3 ∧ triA 1 = 0 := by
  constructor <;> simp [triA, PiLp.add_apply]
lemma triB_coord : triB 0 = √3 / 3 ∧ triB 1 = 1 := by
  constructor <;> simp [triB, PiLp.add_apply]
lemma triC_coord : triC 0 = √3 / 3 ∧ triC 1 = -1 := by
  constructor <;> simp [triC, PiLp.add_apply]

set_option maxHeartbeats 1000000 in
lemma tri_AB : 2 ≤ dist triA triB := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := dist_sq_eq triA triB
  have h1 := triA_coord
  have h2 := triB_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  have hnn : (0:ℝ) ≤ dist triA triB := dist_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
lemma tri_BC : 2 ≤ dist triB triC := by
  have hs := dist_sq_eq triB triC
  have h1 := triB_coord
  have h2 := triC_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  have hnn : (0:ℝ) ≤ dist triB triC := dist_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
lemma tri_AC : 2 ≤ dist triA triC := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := dist_sq_eq triA triC
  have h1 := triA_coord
  have h2 := triC_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  have hnn : (0:ℝ) ≤ dist triA triC := dist_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
lemma tri_insideA : IsometryEquiv.addRight triA '' Circle 1 ⊆ RegularPolygon 3 (2 + 2 * √3) := by
  apply tri_inside
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triA_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triA_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triA_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith

set_option maxHeartbeats 1000000 in
lemma tri_insideB : IsometryEquiv.addRight triB '' Circle 1 ⊆ RegularPolygon 3 (2 + 2 * √3) := by
  apply tri_inside
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triB_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triB_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triB_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith

set_option maxHeartbeats 1000000 in
lemma tri_insideC : IsometryEquiv.addRight triC '' Circle 1 ⊆ RegularPolygon 3 (2 + 2 * √3) := by
  apply tri_inside
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triC_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triC_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hc := triC_coord
    have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
    rw [hc.1, hc.2, htan]
    have hpos : (0:ℝ) < 2 * √3 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- two circles in the triangle of side `2 + 2√3` -/
lemma tri_packing_2 : Nonempty (Packing 2 (Circle 1) (RegularPolygon 3 (2 + 2 * √3))) := by
  refine ⟨{
    embeddings := fun i : Fin 2 => if (i : ℕ) = 0 then IsometryEquiv.addRight triA else IsometryEquiv.addRight triB
    disjoint := ?_
    inside := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simpa using shift_disjoint tri_AB
      | simpa using (shift_disjoint tri_AB).symm
  · intro i
    fin_cases i
    · simpa using tri_insideA
    · simpa using tri_insideB

set_option maxHeartbeats 1000000 in
/-- three circles in the triangle of side `2 + 2√3` -/
lemma tri_packing_3 : Nonempty (Packing 3 (Circle 1) (RegularPolygon 3 (2 + 2 * √3))) := by
  refine ⟨{
    embeddings := fun i : Fin 3 =>
      if (i : ℕ) = 0 then IsometryEquiv.addRight triA else if (i : ℕ) = 1 then IsometryEquiv.addRight triB else IsometryEquiv.addRight triC
    disjoint := ?_
    inside := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simpa using shift_disjoint tri_AB
      | simpa using (shift_disjoint tri_AB).symm
      | simpa using shift_disjoint tri_AC
      | simpa using (shift_disjoint tri_AC).symm
      | simpa using shift_disjoint tri_BC
      | simpa using (shift_disjoint tri_BC).symm
  · intro i
    fin_cases i
    · simpa using tri_insideA
    · simpa using tri_insideB
    · simpa using tri_insideC

/-- the value for two circles in an equilateral triangle -/
theorem cirintri_2_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 2 (Circle 1) (RegularPolygon 3 s))} (2 + 2 * √3) := by
  refine ⟨tri_packing_2, ?_⟩
  intro b hb
  rcases hb with ⟨P⟩
  exact tri_lower (by norm_num) P

/-- the value for three circles in an equilateral triangle -/
theorem cirintri_3_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 3 (Circle 1) (RegularPolygon 3 s))} (2 + 2 * √3) := by
  refine ⟨tri_packing_3, ?_⟩
  intro b hb
  rcases hb with ⟨P⟩
  exact tri_lower (by norm_num) P

end SquarePacking
