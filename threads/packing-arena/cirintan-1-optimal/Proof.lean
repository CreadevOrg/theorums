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

/-- A tan, the right triangle whose two legs have length `leg`, without its border. -/
def Tan (leg : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < leg}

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

/-! ### Points by coordinates -/

noncomputable def pt (a b : ℝ) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) b

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by
  simp [pt, PiLp.add_apply]

@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by
  simp [pt, PiLp.add_apply]

lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, sq]

@[simp] lemma norm_pt_x (a : ℝ) : ‖pt a 0‖ = |a| := by
  have h := norm_sq_eq_coords (pt a 0)
  simp only [pt_zero, pt_one, sq] at h
  nlinarith [norm_nonneg (pt a 0), abs_nonneg a, sq_abs a]

@[simp] lemma norm_pt_y (b : ℝ) : ‖pt 0 b‖ = |b| := by
  have h := norm_sq_eq_coords (pt 0 b)
  simp only [pt_zero, pt_one, sq] at h
  nlinarith [norm_nonneg (pt 0 b), abs_nonneg b, sq_abs b]

lemma norm_pt_diag (e : ℝ) : ‖pt e e‖ = |e| * Real.sqrt 2 := by
  have h := norm_sq_eq_coords (pt e e)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [pt_zero, pt_one, sq] at h
  have hsq : ‖pt e e‖ * ‖pt e e‖ = (|e| * Real.sqrt 2) * (|e| * Real.sqrt 2) := by
    nlinarith [h, h2, sq_abs e]
  have hX : (0:ℝ) ≤ ‖pt e e‖ := norm_nonneg _
  have hY : (0:ℝ) ≤ |e| * Real.sqrt 2 := by positivity
  nlinarith [hsq, hX, hY]

/-- Each coordinate difference of two points is at most their distance. -/
lemma coord_abs_le_dist (q c : ℝ²) : |q 0 - c 0| ≤ dist q c ∧ |q 1 - c 1| ≤ dist q c := by
  have hsub0 : (q - c) 0 = q 0 - c 0 := PiLp.sub_apply ..
  have hsub1 : (q - c) 1 = q 1 - c 1 := PiLp.sub_apply ..
  have hsum : ‖q - c‖ ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsub0, hsub1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hd : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, sq]
  have hdnn : (0:ℝ) ≤ dist q c := dist_nonneg
  constructor
  · nlinarith [sq_nonneg (q 1 - c 1), abs_nonneg (q 0 - c 0), sq_abs (q 0 - c 0),
      hdnn, hsum, hd]
  · nlinarith [sq_nonneg (q 0 - c 0), abs_nonneg (q 1 - c 1), sq_abs (q 1 - c 1),
      hdnn, hsum, hd]

/-! ### Generic lemmas -/

lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show dist (φ p) (φ 0) < 1
    rw [φ.dist_eq, dist_eq_norm, sub_zero]
    have h := hp
    simp only [Circle, Set.mem_ofPred_eq, one_pow] at h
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

/-- The two coordinate differences of a point of a unit disk, together, are less than `√2`. -/
lemma abs_add_le {q c : ℝ²} (h : dist q c < 1) :
    |q 0 - c 0| + |q 1 - c 1| < Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, sq]
  have hsq : (|q 0 - c 0| + |q 1 - c 1|) ^ 2 ≤
      2 * ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := by
    nlinarith [sq_abs (q 0 - c 0), sq_abs (q 1 - c 1),
      sq_nonneg (|q 0 - c 0| - |q 1 - c 1|)]
  have hnn : (0:ℝ) ≤ |q 0 - c 0| + |q 1 - c 1| := by positivity
  have hdnn : (0:ℝ) ≤ dist q c := dist_nonneg
  have hlt : (|q 0 - c 0| + |q 1 - c 1|) ^ 2 < 2 := by
    nlinarith [hsq, hd, h, hdnn]
  nlinarith [hnn, hlt, h2, h2pos]

/-! ### A unit circle in the right isosceles triangle -/

/-- The unit disk at `c` lies in `Tan leg` when `c` is one from both legs and `√2` from the
hypotenuse. -/
lemma disk_inside_tan {leg : ℝ} {c : ℝ²}
    (h1 : 1 ≤ c 0) (h2 : 1 ≤ c 1) (h3 : c 0 + c 1 ≤ leg - Real.sqrt 2) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ Tan leg := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  have hsum := abs_add_le hq
  obtain ⟨hd0, hd1⟩ := coord_abs_le_dist q c
  have h0' : |q 0 - c 0| < 1 := lt_of_le_of_lt hd0 hq
  have h1' : |q 1 - c 1| < 1 := lt_of_le_of_lt hd1 hq
  have hx := le_abs_self (q 0 - c 0)
  have hy := le_abs_self (q 1 - c 1)
  simp only [Tan, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · linarith [(abs_lt.mp h0').1]
  · linarith [(abs_lt.mp h1').1]
  · linarith

/-- A packing of one unit circle from a centre one from both legs and `√2` from the hypotenuse. -/
lemma packing_of_centre {leg : ℝ} (c : ℝ²)
    (h1 : 1 ≤ c 0) (h2 : 1 ≤ c 1) (h3 : c 0 + c 1 ≤ leg - Real.sqrt 2) :
    Nonempty (Packing 1 (Circle 1) (Tan leg)) :=
  ⟨{ embeddings := fun _ => IsometryEquiv.addRight c
     disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
     inside := fun _ => disk_inside_tan h1 h2 h3 }⟩

/-- A point less than one from the centre of a packed circle is inside the triangle. -/
lemma shift_mem {n : ℕ} {leg : ℝ} (P : Packing n (Circle 1) (Tan leg)) (i : Fin n)
    (v : ℝ²) (hv : ‖v‖ < 1) : P.embeddings i 0 + v ∈ Tan leg := by
  apply P.inside i
  rw [image_circle_one]
  show dist (P.embeddings i 0 + v) (P.embeddings i 0) < 1
  rw [dist_eq_norm, show P.embeddings i 0 + v - P.embeddings i 0 = v by abel]
  exact hv

/-- Every centre of a packing is one from both legs and `√2` from the hypotenuse. -/
lemma centre_bounds {n : ℕ} {leg : ℝ} (P : Packing n (Circle 1) (Tan leg)) (i : Fin n) :
    1 ≤ P.embeddings i 0 0 ∧ 1 ≤ P.embeddings i 0 1 ∧
    P.embeddings i 0 0 + P.embeddings i 0 1 ≤ leg - Real.sqrt 2 := by
  have hpos : 0 < P.embeddings i 0 0 ∧ 0 < P.embeddings i 0 1 ∧
      P.embeddings i 0 0 + P.embeddings i 0 1 < leg := by
    have h := shift_mem P i 0 (by simpa using (by norm_num : (0:ℝ) < 1))
    simpa only [Tan, Set.mem_ofPred_eq, PiLp.add_apply, add_zero] using h
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    set e := (P.embeddings i 0 0 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hpos.1]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt (-e) 0) (by
      rw [norm_pt_x, abs_neg, abs_of_pos hepos]
      exact helt)
    simp only [Tan, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, add_zero] at hmem
    linarith [hmem.1]
  · by_contra h
    push Not at h
    set e := (P.embeddings i 0 1 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hpos.2.1]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt 0 (-e)) (by
      rw [norm_pt_y, abs_neg, abs_of_pos hepos]
      exact helt)
    simp only [Tan, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, zero_add] at hmem
    linarith [hmem.2.1]
  · by_contra h
    push Not at h
    -- the distance to the hypotenuse is short: step along its normal
    set D := leg - (P.embeddings i 0 0 + P.embeddings i 0 1) with hD
    have hDpos : 0 < D := by rw [hD]; linarith [hpos.2.2]
    have hDlt : D < Real.sqrt 2 := by rw [hD]; linarith
    obtain ⟨e, hepos, helt, hbig⟩ : ∃ e : ℝ, 0 < e ∧ e * Real.sqrt 2 < 1 ∧ D < 2 * e := by
      have hgap : (0:ℝ) < 1 - D * Real.sqrt 2 / 2 := by nlinarith
      refine ⟨D / 2 + (1 - D * Real.sqrt 2 / 2) / 2, by linarith, ?_, by linarith⟩
      nlinarith [hgap, h2, hDlt, h2pos]
    have hmem := shift_mem P i (pt e e) (by
      rw [norm_pt_diag, abs_of_pos hepos]
      exact helt)
    simp only [Tan, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, add_zero] at hmem
    rw [hD] at hbig
    linarith [hmem.2.2]

/-! ### The bound and the arrangement -/

/-- One unit circle in a right isosceles triangle needs legs at least `2 + √2`. -/
theorem cirintan_1_lower {n : ℕ} (hn : 1 ≤ n) {leg : ℝ}
    (h : Nonempty (Packing n (Circle 1) (Tan leg))) : 2 + Real.sqrt 2 ≤ leg := by
  obtain ⟨P⟩ := h
  have := centre_bounds P ⟨0, hn⟩
  linarith [this.1, this.2.1, this.2.2]

theorem cirintan_1_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 1 (Circle 1) (Tan s))} (2 + Real.sqrt 2) := by
  constructor
  · refine packing_of_centre (pt 1 1) ?_ ?_ ?_
    · simp
    · simp
    · simp
      have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  · intro s hs
    exact cirintan_1_lower (by norm_num) hs

end SquarePacking
