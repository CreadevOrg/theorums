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
public import Mathlib.Tactic

@[expose] public section

open Set Metric
open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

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

lemma mem_circle_one (p : ℝ²) : p ∈ Circle 1 ↔ dist p 0 < 1 := by
  rw [Circle, mem_ofPred_eq, NNReal.coe_one, one_pow, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' zero_lt_one]
  simp only [Real.norm_eq_abs, sq_abs, one_pow]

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

lemma norm_single (a : ℝ) (i : Fin 2) : ‖EuclideanSpace.single i a‖ = |a| := by
  simp

noncomputable def shift (v : ℝ²) : ℝ² ≃ᵢ ℝ² := IsometryEquiv.addRight v

theorem shift_apply (v p : ℝ²) : shift v p = p + v := IsometryEquiv.addRight_apply v p

lemma coord_le_dist (q c : ℝ²) (j : Fin 2) : |q j - c j| ≤ dist q c := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p := 2) (x := q - c) (i := j)
  simpa [PiLp.sub_apply] using this

lemma dist_sq_eq (q c : ℝ²) :
    dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Real.sq_sqrt (by positivity)]

/-- containment in a square forces the centre to be at least one from every side -/
lemma contain_square {s : ℝ} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Square s) :
    1 ≤ (φ 0) 0 ∧ (φ 0) 0 + 1 ≤ s ∧ 1 ≤ (φ 0) 1 ∧ (φ 0) 1 + 1 ≤ s := by
  have hmem : ∀ q : ℝ², dist q (φ 0) < 1 → q ∈ Square s := by
    intro q hq
    exact h (by rw [image_circle_one]; exact hq)
  have hc : (φ 0) ∈ Square s := hmem _ (by simp)
  have hpos : ∀ j : Fin 2, 0 < (φ 0) j := by
    intro j
    fin_cases j
    · exact hc.1
    · exact hc.2.2.1
  have hlt_s : ∀ j : Fin 2, (φ 0) j < s := by
    intro j
    fin_cases j
    · exact hc.2.1
    · exact hc.2.2.2
  have key : ∀ j : Fin 2, 1 ≤ (φ 0) j ∧ (φ 0) j + 1 ≤ s := by
    intro j
    constructor
    · by_contra hlt
      push_neg at hlt
      set ε : ℝ := (1 - (φ 0) j) / 2 with hεdef
      have hε0 : 0 < ε := by rw [hεdef]; linarith
      have hε1 : ε < 1 := by rw [hεdef]; linarith [hpos j]
      have hn : ‖EuclideanSpace.single j (-(1 - ε))‖ = 1 - ε := by
        rw [norm_single, abs_neg, abs_of_pos (by linarith)]
      have hq : (φ 0 + EuclideanSpace.single j (-(1 - ε))) ∈ Square s := by
        apply hmem
        rw [dist_eq_norm, add_sub_cancel_left, hn]
        linarith
      have hval : (φ 0 + EuclideanSpace.single j (-(1 - ε))) j = (φ 0) j + -(1 - ε) := by
        simp
      have hj0 : 0 < (φ 0 + EuclideanSpace.single j (-(1 - ε))) j := by
        fin_cases j
        · exact hq.1
        · exact hq.2.2.1
      rw [hval] at hj0
      linarith
    · by_contra hlt
      push_neg at hlt
      set ε : ℝ := ((φ 0) j + 1 - s) / 2 with hεdef
      have hε0 : 0 < ε := by rw [hεdef]; linarith
      have hε1 : ε < 1 := by rw [hεdef]; linarith [hlt_s j]
      have hn : ‖EuclideanSpace.single j (1 - ε)‖ = 1 - ε := by
        rw [norm_single, abs_of_pos (by linarith)]
      have hq : (φ 0 + EuclideanSpace.single j (1 - ε)) ∈ Square s := by
        apply hmem
        rw [dist_eq_norm, add_sub_cancel_left, hn]
        linarith
      have hval : (φ 0 + EuclideanSpace.single j (1 - ε)) j = (φ 0) j + (1 - ε) := by
        simp
      have hj1 : (φ 0 + EuclideanSpace.single j (1 - ε)) j < s := by
        fin_cases j
        · exact hq.2.1
        · exact hq.2.2.2
      rw [hval] at hj1
      linarith
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

/-- two disjoint unit disks have centres at distance at least two -/
lemma two_centres_apart {S : Set ℝ²} (P : Packing 2 (Circle 1) S) :
    2 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) := by
  by_contra h
  push_neg at h
  have hd : Disjoint ((P.embeddings 0) '' Circle 1) ((P.embeddings 1) '' Circle 1) :=
    P.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [image_circle_one, image_circle_one, disjoint_left] at hd
  have hhalf : ‖(2:ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ (P.embeddings 0 0) (P.embeddings 1 0)) (P.embeddings 0 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ (P.embeddings 0 0) (P.embeddings 1 0)) (P.embeddings 1 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact hd hm0 hm1

/-- a disk of radius one about a centre inside the square stays inside -/
lemma shift_subset_square {s : ℝ} {v : ℝ²}
    (hx : 1 ≤ v 0) (hx' : v 0 + 1 ≤ s) (hy : 1 ≤ v 1) (hy' : v 1 + 1 ≤ s) :
    (shift v) '' Circle 1 ⊆ Square s := by
  intro q hq
  rw [image_circle_one] at hq
  have h0 : shift v 0 = v := by rw [shift_apply, zero_add]
  rw [h0] at hq
  have hq' : dist q v < 1 := hq
  have hxq := coord_le_dist q v 0
  have hyq := coord_le_dist q v 1
  rw [abs_le] at hxq hyq
  exact ⟨by linarith [hxq.2], by linarith [hxq.1], by linarith [hyq.2], by linarith [hyq.1]⟩

theorem cirinsqu_2_lower_bound :
    (2 + √2) ∈ lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (Square s))} := by
  intro s hs
  rcases hs with ⟨P⟩
  obtain ⟨hx0, hx0', hy0, hy0'⟩ := contain_square (P.inside 0)
  obtain ⟨hx1, hx1', hy1, hy1'⟩ := contain_square (P.inside 1)
  have hd := two_centres_apart P
  have hsq2 : √2 * √2 = 2 := by
    rw [← pow_two]; exact Real.sq_sqrt (by norm_num)
  have hdx : |(P.embeddings 0 0) 0 - (P.embeddings 1 0) 0| ≤ s - 2 := by
    rw [abs_le]; constructor <;> linarith
  have hdy : |(P.embeddings 0 0) 1 - (P.embeddings 1 0) 1| ≤ s - 2 := by
    rw [abs_le]; constructor <;> linarith
  have h4 : 4 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) ^ 2 := by nlinarith [hd]
  have hbound : dist (P.embeddings 0 0) (P.embeddings 1 0) ^ 2 ≤ 2 * (s - 2) ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [sq_abs ((P.embeddings 0 0) 0 - (P.embeddings 1 0) 0),
      sq_abs ((P.embeddings 0 0) 1 - (P.embeddings 1 0) 1)]
  have hL : 0 ≤ s - 2 := by
    have := abs_nonneg ((P.embeddings 0 0) 0 - (P.embeddings 1 0) 0)
    linarith
  nlinarith [h4, hbound, hL, hsq2]

/-- the least side is attained: two circles at `(1,1)` and `(1+√2, 1+√2)` -/
theorem cirinsqu_2_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 2 (Circle 1) (Square s))} (2 + √2) := by
  refine ⟨?_, cirinsqu_2_lower_bound⟩
  set v0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 with hv0
  set v1 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 + √2) +
    EuclideanSpace.single (1 : Fin 2) (1 + √2) with hv1
  have hv00 : v0 0 = 1 := by simp [hv0]
  have hv01 : v0 1 = 1 := by simp [hv0]
  have hv10 : v1 0 = 1 + √2 := by simp [hv1]
  have hv11 : v1 1 = 1 + √2 := by simp [hv1]
  have hd : dist v0 v1 = 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hv00, hv01, hv10, hv11]
    rw [show (1 - (1 + √2)) ^ 2 + (1 - (1 + √2)) ^ 2 = 4 from by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    norm_num
  have hdisj : Disjoint ((shift v0) '' Circle 1) ((shift v1) '' Circle 1) := by
    rw [image_circle_one, image_circle_one, disjoint_left]
    intro q hq0 hq1
    have hs0 : shift v0 0 = v0 := by rw [shift_apply, zero_add]
    have hs1 : shift v1 0 = v1 := by rw [shift_apply, zero_add]
    rw [hs0] at hq0
    rw [hs1] at hq1
    have h0 : dist q v0 < 1 := hq0
    have h1 : dist q v1 < 1 := hq1
    have ht := dist_triangle v0 q v1
    rw [hd, dist_comm v0 q] at ht
    linarith
  refine ⟨{
    embeddings := fun i => if i = 0 then shift v0 else shift v1
    disjoint := ?_
    inside := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
  · intro i
    have hs : (0:ℝ) ≤ √2 := Real.sqrt_nonneg 2
    fin_cases i
    · have h1 : 1 ≤ v0 0 := by rw [hv00]
      have h2 : v0 0 + 1 ≤ 2 + √2 := by rw [hv00]; linarith
      have h3 : 1 ≤ v0 1 := by rw [hv01]
      have h4 : v0 1 + 1 ≤ 2 + √2 := by rw [hv01]; linarith
      simpa using shift_subset_square (s := 2 + √2) (v := v0) h1 h2 h3 h4
    · have h1 : 1 ≤ v1 0 := by rw [hv10]; linarith
      have h2 : v1 0 + 1 ≤ 2 + √2 := by rw [hv10]; linarith
      have h3 : 1 ≤ v1 1 := by rw [hv11]; linarith
      have h4 : v1 1 + 1 ≤ 2 + √2 := by rw [hv11]; linarith
      simpa using shift_subset_square (s := 2 + √2) (v := v1) h1 h2 h3 h4

end SquarePacking
