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


/-- The centres at which a unit disk fits inside `S`. -/
def erode (S : Set ℝ²) : Set ℝ² := {x | ∀ p : ℝ², dist p x < 1 → p ∈ S}

lemma addRight_subset_iff_erode {S : Set ℝ²} {x : ℝ²} :
    (IsometryEquiv.addRight x) '' Circle 1 ⊆ S ↔ x ∈ erode S := by
  rw [image_circle_one]
  constructor
  · intro h p hp
    exact h (by simpa using hp)
  · intro h q hq
    exact h q (by simpa using hq)

lemma isometry_image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q : ℝ² | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p 0 ^ 2 + p 1 ^ 2 < 1 := by
      have h := hp
      simp only [Circle, Set.mem_ofPred_eq, NNReal.coe_one, one_pow] at h
      exact h
    have hd : dist (φ p) (φ 0) = dist p 0 := φ.dist_eq p 0
    have hsq : dist p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [dist_sq_eq]
      simp
    have hlt : dist p 0 < 1 := by
      nlinarith [hsq, hp', dist_nonneg (x := p) (y := 0), sq_nonneg (dist p 0 - 1)]
    simp only [Set.mem_ofPred_eq]
    rw [hd]
    exact hlt
  · intro hq
    refine ⟨(φ.symm) q, ?_, ?_⟩
    · have hd : dist ((φ.symm) q) 0 = dist q (φ 0) := by
        have h := φ.symm.dist_eq q (φ 0)
        simpa using h
      have hlt : dist ((φ.symm) q) 0 < 1 := by rw [hd]; exact hq
      have hsq : dist ((φ.symm) q) 0 ^ 2 = ((φ.symm) q) 0 ^ 2 + ((φ.symm) q) 1 ^ 2 := by
        rw [dist_sq_eq]
        simp
      have hlt2 : dist ((φ.symm) q) 0 ^ 2 < 1 := by
        nlinarith [hlt, dist_nonneg (x := (φ.symm) q) (y := 0)]
      simp only [Circle, Set.mem_ofPred_eq, NNReal.coe_one, one_pow]
      linarith [hsq, hlt2]
    · simp

lemma disjoint_unit_disks {x y : ℝ²} (h : 2 ≤ dist x y) :
    Disjoint {q : ℝ² | dist q x < 1} {q : ℝ² | dist q y < 1} := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  simp only [Set.mem_ofPred_eq] at hq1 hq2
  rw [dist_comm q x] at hq1
  linarith [dist_triangle x q y, hq1, hq2]

/-- **Two unit disks fit in a set exactly when two points of its rounded erosion are two apart.**
Nothing needs convexity, so this covers the cross, the L-tromino and the T-tetromino too. -/
theorem two_pieces_iff {S : Set ℝ²} :
    Nonempty (Packing 2 (Circle 1) S) ↔
      ∃ x y : ℝ², x ∈ erode S ∧ y ∈ erode S ∧ 2 ≤ dist x y := by
  constructor
  · rintro ⟨P⟩
    have hx : (P.embeddings 0) 0 ∈ erode S := by
      rw [← addRight_subset_iff_erode]
      intro q hq
      rw [image_circle_one] at hq
      refine P.inside 0 ?_
      rw [isometry_image_circle_one]
      simpa using hq
    have hy : (P.embeddings 1) 0 ∈ erode S := by
      rw [← addRight_subset_iff_erode]
      intro q hq
      rw [image_circle_one] at hq
      refine P.inside 1 ?_
      rw [isometry_image_circle_one]
      simpa using hq
    refine ⟨(P.embeddings 0) 0, (P.embeddings 1) 0, hx, hy, ?_⟩
    have hd : Disjoint ((P.embeddings 0) '' Circle 1) ((P.embeddings 1) '' Circle 1) :=
      P.disjoint (by decide : (0 : Fin 2) ≠ 1)
    rw [isometry_image_circle_one, isometry_image_circle_one, Set.disjoint_left] at hd
    by_contra hlt
    push Not at hlt
    set m : ℝ² := pt (((P.embeddings 0) 0 0 + (P.embeddings 1) 0 0) / 2)
      (((P.embeddings 0) 0 1 + (P.embeddings 1) 0 1) / 2) with hm
    have hmid0 : dist m ((P.embeddings 0) 0)
        = dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2 := by
      have hsq : dist m ((P.embeddings 0) 0) ^ 2
          = (dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2) ^ 2 := by
        rw [div_pow, dist_sq_eq, dist_sq_eq]
        simp [hm, pt]
        ring
      nlinarith [hsq, dist_nonneg (x := m) (y := (P.embeddings 0) 0),
        dist_nonneg (x := (P.embeddings 0) 0) (y := (P.embeddings 1) 0),
        sq_nonneg (dist m ((P.embeddings 0) 0)
          - dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2)]
    have hmid1 : dist m ((P.embeddings 1) 0)
        = dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2 := by
      have hsq : dist m ((P.embeddings 1) 0) ^ 2
          = (dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2) ^ 2 := by
        rw [div_pow, dist_sq_eq, dist_sq_eq]
        simp [hm, pt]
        ring
      nlinarith [hsq, dist_nonneg (x := m) (y := (P.embeddings 1) 0),
        dist_nonneg (x := (P.embeddings 0) 0) (y := (P.embeddings 1) 0),
        sq_nonneg (dist m ((P.embeddings 1) 0)
          - dist ((P.embeddings 0) 0) ((P.embeddings 1) 0) / 2)]
    have hm0 : dist m ((P.embeddings 0) 0) < 1 := by rw [hmid0]; linarith
    have hm1 : dist m ((P.embeddings 1) 0) < 1 := by rw [hmid1]; linarith
    exact hd hm0 hm1
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨⟨fun i => IsometryEquiv.addRight (Fin.cases x (fun _ => y) i), ?_, ?_⟩⟩
    · intro i j hij
      rw [image_circle_one, image_circle_one]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.cases_zero, Fin.cases_succ, IsometryEquiv.addRight_apply, zero_add] <;>
        first
          | exact absurd rfl hij
          | exact disjoint_unit_disks hxy
          | exact (disjoint_unit_disks hxy).symm
    · intro i
      rw [image_circle_one]
      fin_cases i <;>
        simp only [Fin.cases_zero, Fin.cases_succ, IsometryEquiv.addRight_apply, zero_add]
      · exact hx
      · exact hy
