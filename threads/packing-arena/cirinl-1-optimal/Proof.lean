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

/-- An L-tromino, the square of side `2 * side` minus one of its four quarters,
without its border: three squares of side `side`. -/
def LTromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < 2 * side ∧ (p 0 < side ∨ p 1 < side)}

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

lemma abs_lt_one_of_sq_lt_one {a : ℝ} (h : a ^ 2 < 1) : |a| < 1 := by
  have ha : (0:ℝ) ≤ |a| := abs_nonneg a
  nlinarith [sq_abs a, h, ha, sq_nonneg (1 - |a|)]

lemma sq_lt_sq_of_abs_lt {a b : ℝ} (hb : (0:ℝ) < b) (h : |a| < b) : a ^ 2 < b ^ 2 := by
  have ha : (0:ℝ) ≤ |a| := abs_nonneg a
  nlinarith [sq_abs a, h, ha, hb, sq_nonneg (b - |a|)]

lemma abs_le_of_sq_le_sq {a b : ℝ} (hb : (0:ℝ) ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  have ha : (0:ℝ) ≤ |a| := abs_nonneg a
  nlinarith [sq_abs a, h, ha, hb, sq_nonneg (|a| - b)]

/-- `dist` is nonnegative, as a term to hand to `nlinarith`. -/
lemma dist_nonneg' (q c : ℝ²) : (0:ℝ) ≤ dist q c := dist_nonneg

lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show dist (φ p) (φ 0) < 1
    rw [φ.dist_eq, dist_eq_norm, sub_zero]
    have h := hp
    simp only [Circle, Set.mem_ofPred_eq] at h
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

/-! ### What a packing says about its centres -/

/-- The image of the unit circle under an embedding of a packing lies in the container. -/
lemma disk_of_packing {n : ℕ} {S : Set ℝ²} (P : Packing n (Circle 1) S) (i : Fin n) :
    {q : ℝ² | dist q (P.embeddings i 0) < 1} ⊆ S := by
  intro q hq
  apply P.inside i
  rw [image_circle_one]
  exact hq

/-- A point less than one from the centre of a packed circle is inside the container. -/
lemma mem_of_disk {n : ℕ} {S : Set ℝ²} (P : Packing n (Circle 1) S) (i : Fin n)
    {v : ℝ²} (hv : ‖v‖ < 1) : P.embeddings i 0 + v ∈ S := by
  apply disk_of_packing P i
  show dist (P.embeddings i 0 + v) (P.embeddings i 0) < 1
  rwa [dist_eq_norm, add_sub_cancel_left]

/-- Every point outside the container is at least one from a centre. -/
lemma dist_ge_of_not_mem {n : ℕ} {S : Set ℝ²} (P : Packing n (Circle 1) S) (i : Fin n)
    {q : ℝ²} (hq : q ∉ S) : 1 ≤ dist (P.embeddings i 0) q := by
  by_contra h
  rw [not_le] at h
  have hv : ‖q - P.embeddings i 0‖ < 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact h
  have hmem := mem_of_disk P i hv
  rw [add_sub_cancel] at hmem
  exact hq hmem

/-- Each coordinate difference of two points is at most their distance. -/
lemma coord_abs_le_dist (q c : ℝ²) : |q 0 - c 0| ≤ dist q c ∧ |q 1 - c 1| ≤ dist q c := by
  have hd : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := dist_sq_eq q c
  have hdnn : (0:ℝ) ≤ dist q c := dist_nonneg
  constructor
  · nlinarith [sq_nonneg (q 1 - c 1), abs_nonneg (q 0 - c 0), sq_abs (q 0 - c 0), hdnn, hd]
  · nlinarith [sq_nonneg (q 0 - c 0), abs_nonneg (q 1 - c 1), sq_abs (q 1 - c 1), hdnn, hd]

/-- `a ^ 2 ≤ t ^ 2` from `|a| ≤ t`. -/
lemma sq_le_sq_of_abs_le {a t : ℝ} (h : |a| ≤ t) : a ^ 2 ≤ t ^ 2 := by
  have hm := mul_self_le_mul_self (abs_nonneg a) h
  nlinarith [hm, sq_abs a]

/-- The squared distance to a point at distance at least one, in coordinates. -/
lemma sq_of_dist_ge {c : ℝ²} {x y : ℝ} (h : 1 ≤ dist c (pt x y)) :
    1 ≤ (c 0 - x) ^ 2 + (c 1 - y) ^ 2 := by
  have h2 : dist c (pt x y) ^ 2 = (c 0 - x) ^ 2 + (c 1 - y) ^ 2 := by
    rw [dist_sq_eq]
    simp
  nlinarith [h, h2, dist_nonneg' c (pt x y)]


/-- `√2 / 2 ≤ x` from `1 / 2 ≤ x ^ 2` and `0 ≤ x`. -/
lemma sqrt_half_le {x : ℝ} (hx : 0 ≤ x) (h : 1 / 2 ≤ x ^ 2) : Real.sqrt 2 / 2 ≤ x := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [h2, h, hpos, hx, sq_nonneg (x - Real.sqrt 2 / 2), sq_nonneg (x + Real.sqrt 2 / 2)]

/-- The unit circle at `(1, 1)` fits in the L-tromino of side `(2 + √2) / 2`: it touches the two
legs and the re-entrant corner. -/
lemma disk_inside_ltromino {s : ℝ} (hs : (2 + Real.sqrt 2) / 2 ≤ s) :
    IsometryEquiv.addRight (pt 1 1) '' Circle 1 ⊆ LTromino s := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2s : (2:ℝ) ≤ 2 * s := by nlinarith [hs2, Real.sqrt_nonneg 2]
  obtain ⟨hd0, hd1⟩ := coord_abs_le_dist q (pt 1 1)
  simp only [pt_zero, pt_one] at hd0 hd1
  have h0' : |q 0 - 1| < 1 := lt_of_le_of_lt hd0 hq
  have h1' : |q 1 - 1| < 1 := lt_of_le_of_lt hd1 hq
  have hd2 : dist q (pt 1 1) ^ 2 = (q 0 - 1) ^ 2 + (q 1 - 1) ^ 2 := by
    rw [dist_sq_eq]
    simp
  have hdist : dist q (pt 1 1) ^ 2 < 1 := by
    nlinarith [hd2, hq, dist_nonneg' q (pt 1 1)]
  simp only [LTromino, Set.mem_ofPred_eq]
  refine ⟨by linarith [(abs_lt.mp h0').1], by linarith [(abs_lt.mp h0').2],
    by linarith [(abs_lt.mp h1').1], by linarith [(abs_lt.mp h1').2], ?_⟩
  by_contra h
  push Not at h
  have hs1 : Real.sqrt 2 / 2 ≤ s - 1 := by nlinarith
  have e0 : Real.sqrt 2 / 2 ≤ q 0 - 1 := by linarith [h.1]
  have e1 : Real.sqrt 2 / 2 ≤ q 1 - 1 := by linarith [h.2]
  have g0 : (Real.sqrt 2 / 2) ^ 2 ≤ (q 0 - 1) ^ 2 := by
    have hm := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ Real.sqrt 2 / 2) e0
    nlinarith [hm]
  have g1 : (Real.sqrt 2 / 2) ^ 2 ≤ (q 1 - 1) ^ 2 := by
    have hm := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ Real.sqrt 2 / 2) e1
    nlinarith [hm]
  nlinarith [hs2, g0, g1, hdist]

/-- A centre of a unit circle in the L-tromino of side `s` forces `s ≥ (2 + √2) / 2`: the two
legs put it at least one from the axes, and the re-entrant corner at least one from `(s, s)`. -/
lemma ltromino_lower {s : ℝ} (P : Packing 1 (Circle 1) (LTromino s)) :
    (2 + Real.sqrt 2) / 2 ≤ s := by
  set c : ℝ² := P.embeddings 0 0 with hc
  have hmem : c ∈ LTromino s := by
    have h := mem_of_disk P 0 (by simp : ‖(0 : ℝ²)‖ < 1)
    simpa [hc] using h
  have hout : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist c q := by
    intro q hq
    have h := dist_ge_of_not_mem P 0 hq
    simpa [hc] using h
  obtain ⟨hx0, hx2, hy0, hy2, harm⟩ := hmem
  have hspos : 0 < s := by linarith
  -- the legs of the L are at `x = 0` and `y = 0`
  have hlegx : pt 0 (c 1) ∉ LTromino s := by
    intro hmem'
    simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
    linarith [hmem'.1]
  have hlegy : pt (c 0) 0 ∉ LTromino s := by
    intro hmem'
    simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
    linarith [hmem'.2.2.1]
  have hc0 : 1 ≤ c 0 := by
    have h := sq_of_dist_ge (c := c) (x := 0) (y := c 1) (hout _ hlegx)
    have hd : (c 0 - 0) ^ 2 + (c 1 - c 1) ^ 2 = c 0 ^ 2 := by ring
    rw [hd] at h
    have ha : (0:ℝ) < c 0 := hx0
    nlinarith [h, ha]
  have hc1 : 1 ≤ c 1 := by
    have h := sq_of_dist_ge (c := c) (x := c 0) (y := 0) (hout _ hlegy)
    have hd : (c 0 - c 0) ^ 2 + (c 1 - 0) ^ 2 = c 1 ^ 2 := by ring
    rw [hd] at h
    have ha : (0:ℝ) < c 1 := hy0
    nlinarith [h, ha]
  -- the corner opposite the re-entrant one is at `(s, s)`
  have hcorner : 1 ≤ (c 0 - s) ^ 2 + (c 1 - s) ^ 2 := by
    have hq : pt s s ∉ LTromino s := by
      intro hmem'
      simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
      rcases hmem'.2.2.2.2 with h | h <;> linarith
    exact sq_of_dist_ge (hout _ hq)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases lt_or_ge (c 0) s with h0 | h0
  · rcases lt_or_ge (c 1) s with h1 | h1
    · -- the centre is inside the `s × s` square of the two legs
      have e0 : (c 0 - s) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith [h0, hc0]
      have e1 : (c 1 - s) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith [h1, hc1]
      have hs1 : (0:ℝ) ≤ s - 1 := by linarith
      have hsq : (1 / 2 : ℝ) ≤ (s - 1) ^ 2 := by nlinarith [hcorner, e0, e1]
      have := sqrt_half_le hs1 hsq
      linarith
    · -- the centre is above the re-entrant corner: the wall at `x = s` catches it
      have hq : pt s (c 1) ∉ LTromino s := by
        intro hmem'
        simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
        rcases hmem'.2.2.2.2 with h | h <;> linarith
      have h := sq_of_dist_ge (c := c) (x := s) (y := c 1) (hout _ hq)
      have hd : (c 0 - s) ^ 2 + (c 1 - c 1) ^ 2 = (c 0 - s) ^ 2 := by ring
      rw [hd] at h
      nlinarith [h, h0, hc0, hs2, Real.sqrt_nonneg 2]
  · -- the centre is right of the re-entrant corner: the wall at `y = s` catches it
    have h1 : c 1 < s := by
      rcases harm with h | h
      · linarith
      · exact h
    have hq : pt (c 0) s ∉ LTromino s := by
      intro hmem'
      simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
      rcases hmem'.2.2.2.2 with h | h <;> linarith
    have h := sq_of_dist_ge (c := c) (x := c 0) (y := s) (hout _ hq)
    have hd : (c 0 - c 0) ^ 2 + (c 1 - s) ^ 2 = (c 1 - s) ^ 2 := by ring
    rw [hd] at h
    nlinarith [h, h1, hc1, hs2, Real.sqrt_nonneg 2]

theorem cirinl_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (Circle 1) (LTromino s))} ((2 + √2) / 2) := by
  constructor
  · refine ⟨{ embeddings := fun _ => IsometryEquiv.addRight (pt 1 1)
              disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
              inside := fun _ => disk_inside_ltromino (le_refl _) }⟩
  · intro s hs
    obtain ⟨P⟩ := hs
    exact ltromino_lower P

end SquarePacking
