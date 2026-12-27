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

/-- A cross around the origin, the square of side `3 * side` minus a square of side `side`
at each of its corners, without its border: five squares of side `side`. -/
def Cross (side : ℝ) : Set ℝ² :=
  {p : ℝ² | |p 0| < 3 * side / 2 ∧ |p 1| < 3 * side / 2 ∧ (|p 0| < side / 2 ∨ |p 1| < side / 2)}

/-- A T-tetromino, the cross minus its upper square, without its border: four squares of
side `side`. -/
def TTetromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | p ∈ Cross side ∧ p 1 < side / 2}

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


/-! ### The two centres of a packing are two apart -/

/-- The two disks of a packing are disjoint open disks, so their centres are at least two apart. -/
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

lemma disjoint_unit_disks {x y : ℝ²} (h : 2 ≤ dist x y) :
    Disjoint {q : ℝ² | dist q x < 1} {q : ℝ² | dist q y < 1} := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  simp only [Set.mem_ofPred_eq] at hq1 hq2
  rw [dist_comm q x] at hq1
  linarith [dist_triangle x q y, hq1, hq2]

/-! ### The cross: bounds on a single centre -/

/-- Each of the four inner corners of the cross is outside it, so a centre is at least one from
each of them.  This is the finite conjunction over the four corner directions. -/
lemma cross_corner {s : ℝ} {c : ℝ²} (hout : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist c q) :
    ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      1 ≤ (c 0 - ε * (s / 2)) ^ 2 + (c 1 - δ * (s / 2)) ^ 2 := by
  intro ε δ hε hδ
  have hq : pt (ε * (s / 2)) (δ * (s / 2)) ∉ Cross s := by
    intro hmem
    simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      (simp only [one_mul, neg_one_mul, abs_neg] at hmem
       rcases hmem.2.2 with h | h <;> linarith [le_abs_self (s / 2), h])
  exact sq_of_dist_ge (hout _ hq)

/-- In the middle square the sign-matched corner is the nearest one: two nonnegative margins `a`
and `b` with `a ^ 2 + b ^ 2 ≥ 1` give `a + b ≥ 1`, so the two coordinates are at most `s - 1`
apart in total. -/
lemma cross_middle_finish {s : ℝ} {c : ℝ²} (h0 : |c 0| < s / 2) (h1 : |c 1| < s / 2)
    (key : 1 ≤ (s / 2 - |c 0|) ^ 2 + (s / 2 - |c 1|) ^ 2) :
    |c 0| + |c 1| ≤ s - 1 := by
  have hp : 0 ≤ s / 2 - |c 0| := by linarith [abs_nonneg (c 0)]
  have hq : 0 ≤ s / 2 - |c 1| := by linarith [abs_nonneg (c 1)]
  have hsum : 1 ≤ (s / 2 - |c 0|) + (s / 2 - |c 1|) := by
    have hsq : (1:ℝ) ^ 2 ≤ ((s / 2 - |c 0|) + (s / 2 - |c 1|)) ^ 2 := by
      nlinarith [key, hp, hq, mul_nonneg hp hq]
    have h := sq_le_sq.mp hsq
    have hnn : |(s / 2 - |c 0|) + (s / 2 - |c 1|)|
        = (s / 2 - |c 0|) + (s / 2 - |c 1|) := abs_of_nonneg (by linarith)
    rw [hnn] at h
    simpa using h
  linarith

/-- A centre in the vertical arm of the cross, with `s / 2 ≤ |c 0|`, is at least one from the two
horizontal walls beside it; both walls together leave `s ≥ 2` of room for the arm. -/
lemma cross_arm_kill {s : ℝ} {c : ℝ²} (hout : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist c q)
    (h0 : s / 2 ≤ |c 0|) (h1 : |c 1| < s / 2) : 2 ≤ s := by
  have hspos : 0 < s := by
    have := abs_nonneg (c 1)
    linarith
  have habs : |s / 2| = s / 2 := abs_of_pos (by linarith)
  have hq1 : pt (c 0) (s / 2) ∉ Cross s := by
    intro hmem
    simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one, habs] at hmem
    rcases hmem.2.2 with h | h
    · linarith
    · linarith [lt_irrefl (s / 2), h]
  have hq2 : pt (c 0) (-(s / 2)) ∉ Cross s := by
    intro hmem
    simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one, abs_neg, habs] at hmem
    rcases hmem.2.2 with h | h
    · linarith
    · linarith [lt_irrefl (s / 2), h]
  have e1 : 1 ≤ (c 1 - s / 2) ^ 2 := by
    have := sq_of_dist_ge (hout _ hq1)
    simpa using this
  have e2 : 1 ≤ (c 1 + s / 2) ^ 2 := by
    have := sq_of_dist_ge (hout _ hq2)
    simpa [sub_neg_eq_add] using this
  have h1' := abs_lt.mp h1
  have hA : 1 ≤ s / 2 - c 1 := by
    have hneg : c 1 - s / 2 < 0 := by linarith [h1'.2]
    have habs' : (1:ℝ) ≤ |c 1 - s / 2| := by
      have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 1 - s / 2) ^ 2 by linarith)
      simpa using this
    rw [abs_of_neg hneg] at habs'
    linarith
  have hB : 1 ≤ c 1 + s / 2 := by
    have hpos : 0 < c 1 + s / 2 := by linarith [h1'.1]
    have habs' : (1:ℝ) ≤ |c 1 + s / 2| := by
      have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 1 + s / 2) ^ 2 by linarith)
      simpa using this
    rw [abs_of_pos hpos] at habs'
    linarith
  linarith

/-- The same with the two coordinates exchanged. -/
lemma cross_arm_kill' {s : ℝ} {c : ℝ²} (hout : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist c q)
    (h0 : s / 2 ≤ |c 1|) (h1 : |c 0| < s / 2) : 2 ≤ s := by
  have hspos : 0 < s := by
    have := abs_nonneg (c 0)
    linarith
  have habs : |s / 2| = s / 2 := abs_of_pos (by linarith)
  have hq1 : pt (s / 2) (c 1) ∉ Cross s := by
    intro hmem
    simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one, habs] at hmem
    rcases hmem.2.2 with h | h
    · linarith [lt_irrefl (s / 2), h]
    · linarith
  have hq2 : pt (-(s / 2)) (c 1) ∉ Cross s := by
    intro hmem
    simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one, abs_neg, habs] at hmem
    rcases hmem.2.2 with h | h
    · linarith [lt_irrefl (s / 2), h]
    · linarith
  have e1 : 1 ≤ (c 0 - s / 2) ^ 2 := by
    have := sq_of_dist_ge (hout _ hq1)
    simpa using this
  have e2 : 1 ≤ (c 0 + s / 2) ^ 2 := by
    have := sq_of_dist_ge (hout _ hq2)
    simpa [sub_neg_eq_add] using this
  have h1' := abs_lt.mp h1
  have hA : 1 ≤ s / 2 - c 0 := by
    have hneg : c 0 - s / 2 < 0 := by linarith [h1'.2]
    have habs' : (1:ℝ) ≤ |c 0 - s / 2| := by
      have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 0 - s / 2) ^ 2 by linarith)
      simpa using this
    rw [abs_of_neg hneg] at habs'
    linarith
  have hB : 1 ≤ c 0 + s / 2 := by
    have hpos : 0 < c 0 + s / 2 := by linarith [h1'.1]
    have habs' : (1:ℝ) ≤ |c 0 + s / 2| := by
      have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 0 + s / 2) ^ 2 by linarith)
      simpa using this
    rw [abs_of_pos hpos] at habs'
    linarith
  linarith

/-- **A single centre of the cross.** Either the side is at least two, or the centre is in the
middle square and `|c 0| + |c 1| ≤ s - 1`.  The four corner clauses are used one per quadrant,
with the corner in the quadrant of the centre. -/
lemma cross_centre_bound {s : ℝ} {c : ℝ²} (hin : c ∈ Cross s)
    (hout : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist c q) :
    2 ≤ s ∨ |c 0| + |c 1| ≤ s - 1 := by
  have hspos : 0 < s := by
    have h := hin.1
    have := abs_nonneg (c 0)
    linarith
  rcases lt_or_ge (|c 0|) (s / 2) with h0 | h0
  · rcases lt_or_ge (|c 1|) (s / 2) with h1 | h1
    · right
      have key : 1 ≤ (s / 2 - |c 0|) ^ 2 + (s / 2 - |c 1|) ^ 2 := by
        rcases le_total 0 (c 0) with hc0 | hc0 <;> rcases le_total 0 (c 1) with hc1 | hc1
        · have h := cross_corner hout 1 1 (Or.inl rfl) (Or.inl rfl)
          rw [abs_of_nonneg hc0, abs_of_nonneg hc1]
          nlinarith [h]
        · have h := cross_corner hout 1 (-1) (Or.inl rfl) (Or.inr rfl)
          rw [abs_of_nonneg hc0, abs_of_nonpos hc1]
          nlinarith [h]
        · have h := cross_corner hout (-1) 1 (Or.inr rfl) (Or.inl rfl)
          rw [abs_of_nonpos hc0, abs_of_nonneg hc1]
          nlinarith [h]
        · have h := cross_corner hout (-1) (-1) (Or.inr rfl) (Or.inr rfl)
          rw [abs_of_nonpos hc0, abs_of_nonpos hc1]
          nlinarith [h]
      exact cross_middle_finish h0 h1 key
    · left
      exact cross_arm_kill' hout h1 h0
  · rcases lt_or_ge (|c 1|) (s / 2) with h1 | h1
    · left
      exact cross_arm_kill hout h0 h1
    · left
      rcases hin.2.2 with h | h
      · linarith
      · linarith

/-- **Two centres of the cross.** Two points of the erosion at distance two force `s ≥ 2`. -/
lemma cross_two {s : ℝ} {x y : ℝ²} (hx : x ∈ Cross s)
    (hxo : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist x q) (hy : y ∈ Cross s)
    (hyo : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist y q) (hd : 2 ≤ dist x y) : 2 ≤ s := by
  rcases cross_centre_bound hx hxo with h | h
  · exact h
  rcases cross_centre_bound hy hyo with h' | h'
  · exact h'
  set X : ℝ := |x 0| + |y 0| with hX
  set Y : ℝ := |x 1| + |y 1| with hY
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hXY : X + Y ≤ 2 * s - 2 := by rw [hX, hY]; linarith
  have hXY0 : 0 ≤ X + Y := by linarith
  have hT0 : 0 ≤ 2 * s - 2 := by linarith
  have hd2 : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := dist_sq_eq x y
  have e0 : |x 0 - y 0| ≤ X := by
    have h1 : |x 0 - y 0| ≤ |x 0| + |y 0| := by
      have := abs_add_le (x 0) (-(y 0))
      simpa [sub_eq_add_neg] using this
    rw [hX]; linarith
  have e1 : |x 1 - y 1| ≤ Y := by
    have h1 : |x 1 - y 1| ≤ |x 1| + |y 1| := by
      have := abs_add_le (x 1) (-(y 1))
      simpa [sub_eq_add_neg] using this
    rw [hY]; linarith
  have hA : (x 0 - y 0) ^ 2 ≤ X ^ 2 := sq_le_sq_of_abs_le e0
  have hB : (x 1 - y 1) ^ 2 ≤ Y ^ 2 := sq_le_sq_of_abs_le e1
  have h1 : dist x y ^ 2 ≤ (X + Y) ^ 2 := by
    nlinarith [hd2, hA, hB, mul_nonneg hX0 hY0]
  have h2 : (X + Y) ^ 2 ≤ (2 * s - 2) ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self hXY0 hXY
  have h3 : (2:ℝ) ^ 2 ≤ (2 * s - 2) ^ 2 := by
    have h4 : (2:ℝ) ^ 2 ≤ dist x y ^ 2 := by nlinarith [hd]
    linarith
  have h5 : (2:ℝ) ≤ 2 * s - 2 := by
    have := sq_le_sq.mp h3
    rw [abs_of_nonneg hT0] at this
    simpa using this
  linarith


/-- Two unit disks fit in the cross of side two, with centres one either side of the middle. -/
lemma disk_pt_subset_cross_two {a : ℝ} (ha : a = 1 ∨ a = -1) :
    {q : ℝ² | dist q (pt a 0) < 1} ⊆ Cross 2 := by
  have habs : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  intro q hq
  have hsq : dist q (pt a 0) ^ 2 = (q 0 - a) ^ 2 + q 1 ^ 2 := by
    rw [dist_sq_eq]
    simp
  have hq' : dist q (pt a 0) < 1 := hq
  have hd2 : dist q (pt a 0) ^ 2 < 1 := by
    nlinarith [hq', dist_nonneg' q (pt a 0)]
  have hq1 : q 1 ^ 2 < 1 := by nlinarith [hsq, hd2, sq_nonneg (q 0 - a)]
  have hq0 : (q 0 - a) ^ 2 < 1 := by nlinarith [hsq, hd2, sq_nonneg (q 1)]
  have h1 : |q 1| < 1 := abs_lt_one_of_sq_lt_one hq1
  have h0 : |q 0 - a| < 1 := abs_lt_one_of_sq_lt_one hq0
  have hq0' : |q 0| < 3 * (2:ℝ) / 2 := by
    have hle : |q 0| ≤ |q 0 - a| + |a| := by
      calc |q 0| = |(q 0 - a) + a| := by rw [sub_add_cancel]
        _ ≤ |q 0 - a| + |a| := abs_add_le _ _
    rw [habs] at hle
    linarith
  have hq1' : |q 1| < 3 * (2:ℝ) / 2 := by linarith
  rw [Cross, Set.mem_ofPred_eq]
  exact ⟨hq0', hq1', Or.inr (by linarith)⟩

/-! ### The T-tetromino -/

/-- **Two centres of the T-tetromino.** The T-tetromino is the cross minus its upper square, so it
is contained in the cross; a packing in the T is a packing in the cross, and the four diagonal
clauses of the cross give the bound. -/
lemma ttetromino_two {s : ℝ} {x y : ℝ²} (hx : x ∈ TTetromino s)
    (hxo : ∀ q : ℝ², q ∉ TTetromino s → 1 ≤ dist x q) (hy : y ∈ TTetromino s)
    (hyo : ∀ q : ℝ², q ∉ TTetromino s → 1 ≤ dist y q) (hd : 2 ≤ dist x y) : 2 ≤ s :=
  cross_two hx.1 (fun q hq => hxo q (fun hq' => hq hq'.1)) hy.1
    (fun q hq => hyo q (fun hq' => hq hq'.1)) hd

/-- Two unit disks fit in the T-tetromino of side two, with centres one either side of the stem. -/
lemma disk_pt_subset_t_two {a : ℝ} (ha : a = 1 ∨ a = -1) :
    {q : ℝ² | dist q (pt a 0) < 1} ⊆ TTetromino 2 := by
  intro q hq
  have hq' : dist q (pt a 0) < 1 := hq
  have hsq : dist q (pt a 0) ^ 2 = (q 0 - a) ^ 2 + q 1 ^ 2 := by
    rw [dist_sq_eq]
    simp
  have hd2 : dist q (pt a 0) ^ 2 < 1 := by
    nlinarith [hq', dist_nonneg' q (pt a 0)]
  have hq1 : q 1 ^ 2 < 1 := by nlinarith [hsq, hd2, sq_nonneg (q 0 - a)]
  have h1 : |q 1| < 1 := abs_lt_one_of_sq_lt_one hq1
  rw [TTetromino, Set.mem_ofPred_eq]
  exact ⟨disk_pt_subset_cross_two ha hq, by linarith [le_abs_self (q 1)]⟩

theorem cirint_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (TTetromino s))} 2 := by
  constructor
  · refine ⟨⟨fun i => IsometryEquiv.addRight (Fin.cases (pt 1 0) (fun _ => pt (-1) 0) i),
      ?_, ?_⟩⟩
    · intro i j hij
      have htwo : 2 ≤ dist (pt 1 0) (pt (-1) 0) := by
        have h : dist (pt 1 0) (pt (-1) 0) ^ 2 = 4 := by
          rw [dist_sq_eq]
          norm_num
        nlinarith [h, dist_nonneg' (pt 1 0) (pt (-1) 0)]
      rw [image_circle_one, image_circle_one]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [IsometryEquiv.addRight_apply, zero_add]
        exact disjoint_unit_disks htwo
      · simp only [IsometryEquiv.addRight_apply, zero_add]
        exact (disjoint_unit_disks htwo).symm
      · exact absurd rfl hij
    · intro i
      rw [image_circle_one]
      fin_cases i
      · simp only [IsometryEquiv.addRight_apply, zero_add]
        exact disk_pt_subset_t_two (Or.inl rfl)
      · simp only [IsometryEquiv.addRight_apply, zero_add]
        exact disk_pt_subset_t_two (Or.inr rfl)
  · intro s hs
    obtain ⟨P⟩ := hs
    have hxin : P.embeddings 0 0 ∈ TTetromino s := by
      have h := mem_of_disk P 0 (by simp : ‖(0 : ℝ²)‖ < 1)
      simpa using h
    have hyin : P.embeddings 1 0 ∈ TTetromino s := by
      have h := mem_of_disk P 1 (by simp : ‖(0 : ℝ²)‖ < 1)
      simpa using h
    have hxout : ∀ q : ℝ², q ∉ TTetromino s → 1 ≤ dist (P.embeddings 0 0) q := by
      intro q hq
      exact dist_ge_of_not_mem P 0 hq
    have hyout : ∀ q : ℝ², q ∉ TTetromino s → 1 ≤ dist (P.embeddings 1 0) q := by
      intro q hq
      exact dist_ge_of_not_mem P 1 hq
    have hsep : 2 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) :=
      centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
    exact ttetromino_two hxin hxout hyin hyout hsep

end SquarePacking


