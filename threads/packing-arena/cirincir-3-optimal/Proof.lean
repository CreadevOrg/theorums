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
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Tactic

@[expose] public section

open Set Metric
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


/-! ## The geometry of unit disks in a disk -/

lemma mem_circle_one (p : ℝ²) : p ∈ Circle 1 ↔ dist p 0 < 1 := by
  rw [Circle, mem_ofPred_eq, NNReal.coe_one, one_pow, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' zero_lt_one]
  simp only [Real.norm_eq_abs, sq_abs, one_pow]

lemma dist_eq_sqrt (q c : ℝ²) :
    dist q c = Real.sqrt ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_circle_one] at hp
    rw [mem_ofPred_eq, φ.dist_eq]
    exact hp
  · intro hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [mem_circle_one]
    have h : dist (φ.symm q) (φ.symm (φ 0)) = dist q (φ 0) := φ.symm.dist_eq q (φ 0)
    rw [φ.symm_apply_apply] at h
    rw [h]
    exact hq

lemma circle_images_disjoint {c d : ℝ²} (hd : 2 ≤ dist c d) :
    Disjoint ((IsometryEquiv.addRight c) '' Circle 1) ((IsometryEquiv.addRight d) '' Circle 1) := by
  rw [image_circle_one, image_circle_one, disjoint_left]
  intro q hq0 hq1
  have h0 : dist q c < 1 := by simpa using hq0
  have h1 : dist q d < 1 := by simpa using hq1
  have ht := dist_triangle c q d
  rw [dist_comm c q] at ht
  linarith

lemma two_centres_apart {n : ℕ} {S : Set ℝ²} (P : Packing n (Circle 1) S) {i j : Fin n}
    (hij : i ≠ j) : 2 ≤ dist ((P.embeddings i) 0) ((P.embeddings j) 0) := by
  by_contra h
  push_neg at h
  have hd : Disjoint ((P.embeddings i) '' Circle 1) ((P.embeddings j) '' Circle 1) :=
    P.disjoint hij
  rw [image_circle_one, image_circle_one, disjoint_left] at hd
  have hhalf : ‖(2:ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ ((P.embeddings i) 0) ((P.embeddings j) 0)) ((P.embeddings i) 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ ((P.embeddings i) 0) ((P.embeddings j) 0)) ((P.embeddings j) 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact hd hm0 hm1

/-- the free radius: a unit disk moved by `φ` into the disk of radius `s` forces `|φ 0| + 1 ≤ s` -/
lemma free_radius {φ : ℝ² ≃ᵢ ℝ²} {s : ℝ} (hs : 0 ≤ s)
    (h : φ '' Circle 1 ⊆ Circle (Real.toNNReal s)) :
    Real.sqrt ((φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2) + 1 ≤ s := by
  have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := by simp [Real.coe_toNNReal, hs]
  have key : ∀ (u0 u1 t : ℝ), u0 ^ 2 + u1 ^ 2 = 1 → 0 < t → t < 1 →
      ((φ 0) 0 + t * u0) ^ 2 + ((φ 0) 1 + t * u1) ^ 2 < s ^ 2 := by
    intro u0 u1 t hu ht0 ht1
    set v : ℝ² := EuclideanSpace.single (0 : Fin 2) (t * u0) +
      EuclideanSpace.single (1 : Fin 2) (t * u1) with hv
    have hv0 : v 0 = t * u0 := by simp [hv]
    have hv1 : v 1 = t * u1 := by simp [hv]
    have hvlen : dist v 0 = t := by
      rw [dist_eq_sqrt, hv0, hv1]
      simp only [PiLp.zero_apply, sub_zero]
      have hid : (t * u0) ^ 2 + (t * u1) ^ 2 = t ^ 2 * (u0 ^ 2 + u1 ^ 2) := by ring
      rw [hid, hu, mul_one, Real.sqrt_sq (le_of_lt ht0)]
    set X : ℝ² := (φ 0) + v with hX
    have hp : φ.symm X ∈ Circle 1 := by
      rw [mem_circle_one]
      have hdist : dist (φ.symm X) 0 = dist X (φ 0) := by
        have := φ.symm.dist_eq X (φ 0)
        rwa [φ.symm_apply_apply] at this
      rw [hdist, hX]
      have hmove : dist ((φ 0) + v) (φ 0) = dist v 0 := by
        rw [dist_eq_sqrt, dist_eq_sqrt]
        simp [hv0, hv1]
      rw [hmove, hvlen]
      exact ht1
    have hin : X ∈ Circle (Real.toNNReal s) := by
      have := h (mem_image_of_mem φ hp)
      rwa [φ.apply_symm_apply] at this
    simp only [Circle, mem_ofPred_eq, hcoe] at hin
    have hx0 : X 0 = (φ 0) 0 + t * u0 := by simp [hX, hv0]
    have hx1 : X 1 = (φ 0) 1 + t * u1 := by simp [hX, hv1]
    rw [hx0, hx1] at hin
    exact hin
  have limit : ∀ X : ℝ, (∀ t : ℝ, 0 < t → t < 1 → X + t < s) → X + 1 ≤ s := by
    intro X hX
    rw [le_iff_forall_pos_le_add]
    intro ε hε
    have hδ0 : 0 < min ε 1 := lt_min hε one_pos
    have hδ1 : min ε 1 ≤ 1 := min_le_right _ _
    have hδε : min ε 1 ≤ ε := min_le_left _ _
    have h1 : 1 - min ε 1 / 2 < 1 := by linarith
    have h0 : 0 < 1 - min ε 1 / 2 := by linarith
    have := hX _ h0 h1
    linarith
  set r : ℝ := Real.sqrt ((φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2) with hr
  have hr2 : r ^ 2 = (φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hr0 with hz | hpos
  · rw [← hz, zero_add, show (1:ℝ) = 0 + 1 by norm_num]
    apply limit 0
    intro t ht0 ht1
    have h1 := key 1 0 t (by norm_num) ht0 ht1
    have h2 := key (-1) 0 t (by norm_num) ht0 ht1
    have hc : (φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2 = 0 := by rw [← hr2, ← hz]; ring
    nlinarith
  · have hne : r ≠ 0 := ne_of_gt hpos
    have hu : ((φ 0) 0 / r) ^ 2 + ((φ 0) 1 / r) ^ 2 = 1 := by
      field_simp
      nlinarith [hr2]
    apply limit r
    intro t ht0 ht1
    have h1 := key ((φ 0) 0 / r) ((φ 0) 1 / r) t hu ht0 ht1
    have hexp : ((φ 0) 0 + t * ((φ 0) 0 / r)) ^ 2 + ((φ 0) 1 + t * ((φ 0) 1 / r)) ^ 2
        = (r + t) ^ 2 := by
      field_simp
      nlinarith [hr2]
    have h2 : (r + t) ^ 2 < s ^ 2 := by rw [← hexp]; exact h1
    nlinarith [h2, hr0, ht0, hs]

/-- a unit disk moved by `φ` stays in the disk of radius `s`, from the free radius -/
lemma disk_inside_circle {φ : ℝ² ≃ᵢ ℝ²} {s : ℝ}
    (h : Real.sqrt ((φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2) + 1 ≤ s) :
    φ '' Circle 1 ⊆ Circle (Real.toNNReal s) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [mem_circle_one] at hp
  have hs0 : 0 ≤ s := by
    have hR := Real.sqrt_nonneg ((φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2)
    linarith
  have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := by simp [Real.coe_toNNReal, hs0]
  rw [Circle, mem_ofPred_eq, hcoe]
  have h1 : dist (φ p) 0 ≤ dist (φ p) (φ 0) + dist (φ 0) 0 := dist_triangle _ _ _
  have h2 : dist (φ p) (φ 0) = dist p 0 := φ.dist_eq p 0
  have h3 : dist (φ 0) 0 = Real.sqrt ((φ 0) 0 ^ 2 + ((φ 0) 1) ^ 2) := by
    rw [dist_eq_sqrt]; simp
  rw [h2, h3] at h1
  have h4 : dist (φ p) 0 < s := by linarith
  have h5 : dist (φ p) 0 ^ 2 = (φ p) 0 ^ 2 + (φ p) 1 ^ 2 := by
    rw [dist_eq_sqrt]
    simp only [PiLp.zero_apply, sub_zero]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h6 : (0:ℝ) ≤ dist (φ p) 0 := dist_nonneg
  nlinarith [h4, h5, h6]

/-! ## The sum of squares identity -/

lemma sum_sq_three (p0 p1 p2 : ℝ²) :
    dist p0 p1 ^ 2 + dist p1 p2 ^ 2 + dist p2 p0 ^ 2
      = 3 * ((p0 0) ^ 2 + (p0 1) ^ 2 + ((p1 0) ^ 2 + (p1 1) ^ 2) + ((p2 0) ^ 2 + (p2 1) ^ 2))
        - (((p0 0) + p1 0 + p2 0) ^ 2 + ((p0 1) + p1 1 + p2 1) ^ 2) := by
  have e0 := dist_eq_sqrt p0 p1
  have e1 := dist_eq_sqrt p1 p2
  have e2 := dist_eq_sqrt p2 p0
  rw [e0, e1, e2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  ring

/-! ## Three circles in a circle -/

theorem cirincir_3_lower_bound :
    (1 + 2 / √3) ∈ lowerBounds {s : ℝ | Nonempty (Packing 3 (Circle 1) (Circle (Real.toNNReal s)))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  have hs0 : 0 ≤ s := by
    have h0 : (0:ℝ²) ∈ Circle 1 := by
      rw [Circle, mem_ofPred_eq, NNReal.coe_one, one_pow]; norm_num
    have h1 : (P.embeddings 0) 0 ∈ Circle (Real.toNNReal s) :=
      P.inside 0 (mem_image_of_mem (P.embeddings 0) h0)
    simp only [Circle, mem_ofPred_eq] at h1
    have h2 : (0:ℝ) < ((Real.toNNReal s : ℝ≥0) : ℝ) := by
      nlinarith [h1, sq_nonneg ((P.embeddings 0) 0 0), sq_nonneg ((P.embeddings 0) 0 1)]
    have h3 : (0:ℝ) < s := by
      have h4 : (0:ℝ) < max s 0 := by simpa [Real.coe_toNNReal] using h2
      rcases lt_max_iff.mp h4 with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    linarith
  have key : ∀ i : Fin 3, (P.embeddings i) 0 0 ^ 2 + ((P.embeddings i) 0) 1 ^ 2 ≤ (s - 1) ^ 2 := by
    intro i
    have hfr := free_radius (φ := P.embeddings i) hs0 (P.inside i)
    have hsq : Real.sqrt ((P.embeddings i) 0 0 ^ 2 + ((P.embeddings i) 0) 1 ^ 2) ^ 2
        = (P.embeddings i) 0 0 ^ 2 + ((P.embeddings i) 0) 1 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith [hfr, hsq, Real.sqrt_nonneg ((P.embeddings i) 0 0 ^ 2 + ((P.embeddings i) 0) 1 ^ 2)]
  have d01 : 2 ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) := two_centres_apart P (by decide)
  have d12 : 2 ≤ dist ((P.embeddings 1) 0) ((P.embeddings 2) 0) := two_centres_apart P (by decide)
  have d20 : 2 ≤ dist ((P.embeddings 2) 0) ((P.embeddings 0) 0) := two_centres_apart P (by decide)
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have hid := sum_sq_three ((P.embeddings 0) 0) ((P.embeddings 1) 0) ((P.embeddings 2) 0)
  have hnn : (0:ℝ) ≤ (((P.embeddings 0) 0 0) + ((P.embeddings 1) 0) 0 + ((P.embeddings 2) 0) 0) ^ 2
    + ((((P.embeddings 0) 0) 1) + (((P.embeddings 1) 0) 1) + (((P.embeddings 2) 0) 1)) ^ 2 := by
    positivity
  have h9 : dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) ^ 2
      + dist ((P.embeddings 1) 0) ((P.embeddings 2) 0) ^ 2
      + dist ((P.embeddings 2) 0) ((P.embeddings 0) 0) ^ 2 ≤ 9 * (s - 1) ^ 2 := by
    nlinarith [hid, k0, k1, k2, hnn]
  have h12 : (12:ℝ) ≤ dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) ^ 2
      + dist ((P.embeddings 1) 0) ((P.embeddings 2) 0) ^ 2
      + dist ((P.embeddings 2) 0) ((P.embeddings 0) 0) ^ 2 := by
    nlinarith [d01, d12, d20, sq_nonneg (dist ((P.embeddings 0) 0) ((P.embeddings 1) 0)),
      sq_nonneg (dist ((P.embeddings 1) 0) ((P.embeddings 2) 0)),
      sq_nonneg (dist ((P.embeddings 2) 0) ((P.embeddings 0) 0))]
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0:ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hmain : (1:ℝ) + 2 / √3 ≤ s := by
    have hq : (2 / √3) ^ 2 = 4 / 3 := by
      field_simp
      nlinarith [hsq3]
    have hge : (4:ℝ) / 3 ≤ (s - 1) ^ 2 := by nlinarith [h9, h12]
    have hs1 : (0:ℝ) ≤ s - 1 := by nlinarith [hge]
    have hpos : (0:ℝ) < 2 / √3 := by positivity
    nlinarith [hge, hq, hs1, hpos, sq_nonneg (s - 1 - 2 / √3), sq_nonneg (s - 1 + 2 / √3)]
  exact hmain

lemma dist_sq (q c : ℝ²) : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_sqrt]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- the three centres of the arrangement: distance `2/sqrt 3` from the origin -/
noncomputable def tri3 (i : Fin 3) : ℝ² :=
  match i with
  | 0 => EuclideanSpace.single 0 (2 / √3)
  | 1 => EuclideanSpace.single 0 (-(1 / √3)) + EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 (-(1 / √3)) + EuclideanSpace.single 1 (-1)

lemma tri3_dist {i j : Fin 3} (hij : i ≠ j) : 2 ≤ dist (tri3 i) (tri3 j) := by
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (tri3 i) (tri3 j) ^ 2 = 4 := by
    rw [dist_sq]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [tri3]; field_simp; nlinarith [hs3])
  have hnn : (0:ℝ) ≤ dist (tri3 i) (tri3 j) := dist_nonneg
  nlinarith [hsq, hnn, sq_nonneg (dist (tri3 i) (tri3 j) - 2)]

lemma tri3_norm (i : Fin 3) :
    Real.sqrt ((tri3 i) 0 ^ 2 + ((tri3 i) 1) ^ 2) = 2 / √3 := by
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0:ℝ) < 2 / √3 := by positivity
  have hq : (2 / √3) ^ 2 = 4 / 3 := by
    field_simp
    nlinarith [hs3]
  have h1 : (tri3 i) 0 ^ 2 + ((tri3 i) 1) ^ 2 = (2 / √3) ^ 2 := by
    fin_cases i <;> simp [tri3] <;> (try field_simp) <;> nlinarith [hs3, hq]
  rw [h1, Real.sqrt_sq (le_of_lt hpos)]

theorem cirincir_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (Circle 1) (Circle (Real.toNNReal s)))} (1 + 2 / √3) := by
  constructor
  · refine ⟨{
      embeddings := fun i => IsometryEquiv.addRight (tri3 i)
      disjoint := ?_
      inside := ?_ }⟩
    · intro i j hij
      exact circle_images_disjoint (tri3_dist hij)
    · intro i
      apply disk_inside_circle
      have h0 : (IsometryEquiv.addRight (tri3 i)) 0 = tri3 i := by simp
      rw [h0, tri3_norm i]
      linarith
  · exact cirincir_3_lower_bound

end SquarePacking

