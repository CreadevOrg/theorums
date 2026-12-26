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

/-- The right isosceles triangle of leg `leg`, without its border. -/
def Tan (leg : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < leg}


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

/-! ## The right triangle

`Tan leg` is the open right isosceles triangle `0 < x`, `0 < y`, `x + y < leg`. A centre whose
unit disk lies inside is at least one from each of the three sides. -/

/-- the three margins of a centre in the right triangle -/
lemma tan_margins {leg : ℝ} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Tan leg) :
    1 ≤ (φ 0) 0 ∧ 1 ≤ (φ 0) 1 ∧ (φ 0) 0 + (φ 0) 1 ≤ leg - √2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have key : ∀ p : ℝ², dist p (φ 0) < 1 → p ∈ Tan leg := by
    intro p hp
    exact h (by rw [image_circle_one]; exact hp)
  have hb0 : ∀ p : ℝ², dist p (φ 0) < 1 → p 0 * (-1) + p 1 * 0 < 0 := by
    intro p hp
    have h2 := (key p hp).1
    linarith
  have hb1 : ∀ p : ℝ², dist p (φ 0) < 1 → p 0 * 0 + p 1 * (-1) < 0 := by
    intro p hp
    have h2 := (key p hp).2.1
    linarith
  have hb2 : ∀ p : ℝ², dist p (φ 0) < 1 → p 0 * (1/√2) + p 1 * (1/√2) < leg * (1/√2) := by
    intro p hp
    have h2 := (key p hp).2.2
    have hpos : (0:ℝ) < 1/√2 := by positivity
    nlinarith [h2, hpos]
  have m0 := margin_of_mem (r := 0) (a := -1) (b := 0) (by norm_num) (q := φ 0) hb0
  have m1 := margin_of_mem (r := 0) (a := 0) (b := -1) (by norm_num) (q := φ 0) hb1
  have m2 := margin_of_mem (r := leg * (1/√2)) (a := 1/√2) (b := 1/√2) (by
    have h3 : (1/√2) ^ 2 + (1/√2) ^ 2 = 1 := by
      field_simp
      nlinarith
    exact h3) (q := φ 0) hb2
  have hm2' : ((φ 0) 0 * (1/√2) + (φ 0) 1 * (1/√2) + 1) * √2 ≤ leg := by
    have he : leg * (1/√2) = leg / √2 := by ring
    rw [he] at m2
    exact (le_div_iff₀ hs2pos).mp m2
  have hcancel : (1/√2) * √2 = 1 := by field_simp
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [hm2', hcancel]

/-- among three numbers in `[-L, L]` two are within `L` of each other -/
lemma three_close {a b c L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) :
    |a - b| ≤ L ∨ |a - c| ≤ L ∨ |b - c| ≤ L := by
  have ha' : -L ≤ a ∧ a ≤ L := abs_le.mp ha
  have hb' : -L ≤ b ∧ b ≤ L := abs_le.mp hb
  have hc' : -L ≤ c ∧ c ≤ L := abs_le.mp hc
  rcases lt_or_ge 0 a with ha0 | ha0 <;> rcases lt_or_ge 0 b with hb0 | hb0 <;>
    rcases lt_or_ge 0 c with hc0 | hc0
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- a bound on `|a|` bounds `a ^ 2` -/
lemma sq_le_sq_of_abs_le {a L : ℝ} (h : |a| ≤ L) : a ^ 2 ≤ L ^ 2 := by
  have h1 := sq_abs a
  have h2 : (0:ℝ) ≤ L := le_trans (abs_nonneg a) h
  have h3 : a ^ 2 ≤ |a| ^ 2 := by rw [h1]
  nlinarith [h, sq_abs a, abs_nonneg a]

set_option maxHeartbeats 1000000 in
/-- three centres pairwise two apart in the right triangle force the leg -/
lemma tan_arith {leg x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (a1 : 1 ≤ x₁) (b1 : 1 ≤ y₁) (c1 : x₁ + y₁ ≤ leg - √2)
    (a2 : 1 ≤ x₂) (b2 : 1 ≤ y₂) (c2 : x₂ + y₂ ≤ leg - √2)
    (a3 : 1 ≤ x₃) (b3 : 1 ≤ y₃) (c3 : x₃ + y₃ ≤ leg - √2)
    (d12 : 4 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)
    (d13 : 4 ≤ (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2)
    (d23 : 4 ≤ (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2) :
    4 + √2 ≤ leg := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : (0:ℝ) ≤ √2 := Real.sqrt_nonneg 2
  set L : ℝ := leg - √2 - 2 with hL
  -- each `x - y` and each `x + y - 2` is bounded by the eroded leg
  have hu1 : |(x₁ - 1) - (y₁ - 1)| ≤ L := by
    rw [abs_le]; constructor <;> linarith
  have hu2 : |(x₂ - 1) - (y₂ - 1)| ≤ L := by
    rw [abs_le]; constructor <;> linarith
  have hu3 : |(x₃ - 1) - (y₃ - 1)| ≤ L := by
    rw [abs_le]; constructor <;> linarith
  rcases three_close hu1 hu2 hu3 with h | h | h
  · have hs12 : |((x₁ - 1) + (y₁ - 1)) - ((x₂ - 1) + (y₂ - 1))| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have hkey : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2
        = (((x₁ - 1) + (y₁ - 1)) - ((x₂ - 1) + (y₂ - 1))) ^ 2 / 2
          + (((x₁ - 1) - (y₁ - 1)) - ((x₂ - 1) - (y₂ - 1))) ^ 2 / 2 := by ring
    have hL2 : 4 ≤ L ^ 2 := by
      rw [hkey] at d12
      nlinarith [d12, sq_le_sq_of_abs_le h, sq_le_sq_of_abs_le hs12]
    rw [hL] at hL2
    nlinarith [hs2, hs2n, hL2]
  · have hs13 : |((x₁ - 1) + (y₁ - 1)) - ((x₃ - 1) + (y₃ - 1))| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have hkey : (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2
        = (((x₁ - 1) + (y₁ - 1)) - ((x₃ - 1) + (y₃ - 1))) ^ 2 / 2
          + (((x₁ - 1) - (y₁ - 1)) - ((x₃ - 1) - (y₃ - 1))) ^ 2 / 2 := by ring
    have hL2 : 4 ≤ L ^ 2 := by
      rw [hkey] at d13
      nlinarith [d13, sq_le_sq_of_abs_le h, sq_le_sq_of_abs_le hs13]
    rw [hL] at hL2
    nlinarith [hs2, hs2n, hL2]
  · have hs23 : |((x₂ - 1) + (y₂ - 1)) - ((x₃ - 1) + (y₃ - 1))| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have hkey : (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2
        = (((x₂ - 1) + (y₂ - 1)) - ((x₃ - 1) + (y₃ - 1))) ^ 2 / 2
          + (((x₂ - 1) - (y₂ - 1)) - ((x₃ - 1) - (y₃ - 1))) ^ 2 / 2 := by ring
    have hL2 : 4 ≤ L ^ 2 := by
      rw [hkey] at d23
      nlinarith [d23, sq_le_sq_of_abs_le h, sq_le_sq_of_abs_le hs23]
    rw [hL] at hL2
    nlinarith [hs2, hs2n, hL2]

/-! ## The arrangement at `4 + √2` -/

/-- the hypotenuse margin from the sum of the coordinates -/
lemma tan_margin_of_sum {leg x y : ℝ} (h : x + y + √2 ≤ leg) :
    x * (1/√2) + y * (1/√2) + 1 ≤ leg * (1/√2) := by
  have hsqrt : √2 * (1/√2) = 1 := by field_simp
  have hpos : (0:ℝ) < 1/√2 := by positivity
  have hmul : (x + y + √2) * (1/√2) ≤ leg * (1/√2) := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  nlinarith [hmul, hsqrt]

/-- a centre with the three margins puts its disk in the triangle -/
lemma tan_inside {leg : ℝ} {q : ℝ²}
    (h0 : q 0 * (-1) + q 1 * 0 + 1 ≤ 0)
    (h1 : q 0 * 0 + q 1 * (-1) + 1 ≤ 0)
    (h2 : q 0 * (1/√2) + q 1 * (1/√2) + 1 ≤ leg * (1/√2)) :
    IsometryEquiv.addRight q '' Circle 1 ⊆ Tan leg := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hunit : (1/√2) ^ 2 + (1/√2) ^ 2 = 1 := by
    field_simp
    nlinarith [hs2]
  intro p hp
  rw [image_circle_one] at hp
  have hq : (IsometryEquiv.addRight q) 0 = q := by simp
  rw [hq] at hp
  have m0 := mem_of_margin (a := -1) (b := 0) (by norm_num) (q := q) h0 p hp
  have m1 := mem_of_margin (a := 0) (b := -1) (by norm_num) (q := q) h1 p hp
  have m2 := mem_of_margin (a := 1/√2) (b := 1/√2) hunit (q := q) h2 p hp
  refine ⟨by linarith, by linarith, ?_⟩
  have hm2' : (p 0 * (1/√2) + p 1 * (1/√2)) * √2 < leg * (1/√2) * √2 :=
    mul_lt_mul_of_pos_right m2 hs2pos
  have hprod : (1/√2) * √2 = 1 := by field_simp
  nlinarith [hm2', hprod]

noncomputable def tanA : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
noncomputable def tanB : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) 3 + EuclideanSpace.single (1 : Fin 2) 1
noncomputable def tanC : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 3

lemma tanA_coord : tanA 0 = 1 ∧ tanA 1 = 1 := by
  constructor <;> simp [tanA, PiLp.add_apply]
lemma tanB_coord : tanB 0 = 3 ∧ tanB 1 = 1 := by
  constructor <;> simp [tanB, PiLp.add_apply]
lemma tanC_coord : tanC 0 = 1 ∧ tanC 1 = 3 := by
  constructor <;> simp [tanC, PiLp.add_apply]

set_option maxHeartbeats 1000000 in
lemma tan_AB : 2 ≤ dist tanA tanB := by
  have hs := dist_sq_eq tanA tanB
  have h1 := tanA_coord
  have h2 := tanB_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  nlinarith [(dist_nonneg : (0:ℝ) ≤ dist tanA tanB)]

set_option maxHeartbeats 1000000 in
lemma tan_AC : 2 ≤ dist tanA tanC := by
  have hs := dist_sq_eq tanA tanC
  have h1 := tanA_coord
  have h2 := tanC_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  nlinarith [(dist_nonneg : (0:ℝ) ≤ dist tanA tanC)]

set_option maxHeartbeats 1000000 in
lemma tan_BC : 2 ≤ dist tanB tanC := by
  have hs := dist_sq_eq tanB tanC
  have h1 := tanB_coord
  have h2 := tanC_coord
  rw [h1.1, h1.2, h2.1, h2.2] at hs
  nlinarith [(dist_nonneg : (0:ℝ) ≤ dist tanB tanC)]

set_option maxHeartbeats 1000000 in
lemma tan_insideA : IsometryEquiv.addRight tanA '' Circle 1 ⊆ Tan (4 + √2) := by
  apply tan_inside
  · have h := tanA_coord; rw [h.1, h.2]; norm_num
  · have h := tanA_coord; rw [h.1, h.2]; norm_num
  · have h := tanA_coord; rw [h.1, h.2]
    exact tan_margin_of_sum (by linarith)

set_option maxHeartbeats 1000000 in
lemma tan_insideB : IsometryEquiv.addRight tanB '' Circle 1 ⊆ Tan (4 + √2) := by
  apply tan_inside
  · have h := tanB_coord; rw [h.1, h.2]; norm_num
  · have h := tanB_coord; rw [h.1, h.2]; norm_num
  · have h := tanB_coord; rw [h.1, h.2]
    exact tan_margin_of_sum (by linarith)

set_option maxHeartbeats 1000000 in
lemma tan_insideC : IsometryEquiv.addRight tanC '' Circle 1 ⊆ Tan (4 + √2) := by
  apply tan_inside
  · have h := tanC_coord; rw [h.1, h.2]; norm_num
  · have h := tanC_coord; rw [h.1, h.2]; norm_num
  · have h := tanC_coord; rw [h.1, h.2]
    exact tan_margin_of_sum (by linarith)

set_option maxHeartbeats 1000000 in
/-- three circles in a right triangle of leg `4 + √2` -/
lemma tan_lower {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (P : Packing n (Circle 1) (Tan s)) : 4 + √2 ≤ s := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  set i2 : Fin n := ⟨2, by omega⟩ with hi2
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [hi0, hi1] at this
  have h02 : i0 ≠ i2 := by
    intro h; have := congrArg Fin.val h; simp [hi0, hi2] at this
  have h12 : i1 ≠ i2 := by
    intro h; have := congrArg Fin.val h; simp [hi1, hi2] at this
  have m0 := tan_margins (P.inside i0)
  have m1 := tan_margins (P.inside i1)
  have m2 := tan_margins (P.inside i2)
  have d01 : 2 ≤ dist (P.embeddings i0 0) (P.embeddings i1 0) := centres_apart (P.disjoint h01)
  have d02 : 2 ≤ dist (P.embeddings i0 0) (P.embeddings i2 0) := centres_apart (P.disjoint h02)
  have d12 : 2 ≤ dist (P.embeddings i1 0) (P.embeddings i2 0) := centres_apart (P.disjoint h12)
  have sq01 : 4 ≤ ((P.embeddings i0 0) 0 - (P.embeddings i1 0) 0) ^ 2
      + ((P.embeddings i0 0) 1 - (P.embeddings i1 0) 1) ^ 2 := by
    have hs := dist_sq_eq (P.embeddings i0 0) (P.embeddings i1 0)
    nlinarith [d01, (dist_nonneg : (0:ℝ) ≤ dist (P.embeddings i0 0) (P.embeddings i1 0))]
  have sq02 : 4 ≤ ((P.embeddings i0 0) 0 - (P.embeddings i2 0) 0) ^ 2
      + ((P.embeddings i0 0) 1 - (P.embeddings i2 0) 1) ^ 2 := by
    have hs := dist_sq_eq (P.embeddings i0 0) (P.embeddings i2 0)
    nlinarith [d02, (dist_nonneg : (0:ℝ) ≤ dist (P.embeddings i0 0) (P.embeddings i2 0))]
  have sq12 : 4 ≤ ((P.embeddings i1 0) 0 - (P.embeddings i2 0) 0) ^ 2
      + ((P.embeddings i1 0) 1 - (P.embeddings i2 0) 1) ^ 2 := by
    have hs := dist_sq_eq (P.embeddings i1 0) (P.embeddings i2 0)
    nlinarith [d12, (dist_nonneg : (0:ℝ) ≤ dist (P.embeddings i1 0) (P.embeddings i2 0))]
  exact tan_arith m0.1 m0.2.1 m0.2.2 m1.1 m1.2.1 m1.2.2 m2.1 m2.2.1 m2.2.2 sq01 sq02 sq12

set_option maxHeartbeats 1000000 in
/-- three circles in the right triangle of leg `4 + √2` -/
lemma tan_packing_3 : Nonempty (Packing 3 (Circle 1) (Tan (4 + √2))) := by
  refine ⟨{
    embeddings := fun i : Fin 3 =>
      if (i : ℕ) = 0 then IsometryEquiv.addRight tanA
      else if (i : ℕ) = 1 then IsometryEquiv.addRight tanB else IsometryEquiv.addRight tanC
    disjoint := ?_
    inside := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simpa using shift_disjoint tan_AB
      | simpa using (shift_disjoint tan_AB).symm
      | simpa using shift_disjoint tan_AC
      | simpa using (shift_disjoint tan_AC).symm
      | simpa using shift_disjoint tan_BC
      | simpa using (shift_disjoint tan_BC).symm
  · intro i
    fin_cases i
    · simpa using tan_insideA
    · simpa using tan_insideB
    · simpa using tan_insideC

/-- three unit circles in a right isosceles triangle need leg `4 + √2` -/
theorem cirintan_3_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 3 (Circle 1) (Tan s))} (4 + √2) := by
  refine ⟨tan_packing_3, ?_⟩
  intro b hb
  rcases hb with ⟨P⟩
  exact tan_lower (by norm_num) P

end SquarePacking
