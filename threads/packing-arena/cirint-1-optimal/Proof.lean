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


/-- `8 / 5 ≤ s` from `1 ≤ (s / 2) ^ 2 + (s - 1) ^ 2` and `0 < s`: the inradius of the
T-tetromino of side `s` is `5 s / 8`. -/
lemma eight_fifths_of_ineq {s : ℝ} (hs : 0 < s) (h : 1 ≤ (s / 2) ^ 2 + (s - 1) ^ 2) :
    8 / 5 ≤ s := by
  have hfac : 0 ≤ s * (5 * s / 4 - 2) := by nlinarith [h]
  rcases lt_or_ge (5 * s / 4 - 2) 0 with hc | hc
  · have hm := mul_neg_of_pos_of_neg hs hc
    nlinarith [hfac, hm]
  · linarith

lemma disk_inside_ttetromino {s : ℝ} (hs : 8 / 5 ≤ s) :
    IsometryEquiv.addRight (pt 0 (-(s / 8))) '' Circle 1 ⊆ TTetromino s := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  obtain ⟨hd0, hd1⟩ := coord_abs_le_dist q (pt 0 (-(s / 8)))
  simp only [pt_zero, pt_one] at hd0 hd1
  have h0' : |q 0| < 1 := by
    have h : |q 0 - 0| < 1 := lt_of_le_of_lt hd0 hq
    simpa using h
  have h1' : |q 1 + s / 8| < 1 := by
    have h : |q 1 - (-(s / 8))| < 1 := lt_of_le_of_lt hd1 hq
    simpa using h
  have hq1 := abs_lt.mp h1'
  have hspos : (0:ℝ) < s := by linarith
  have hdist : dist q (pt 0 (-(s / 8))) ^ 2 = (q 0 - 0) ^ 2 + (q 1 + s / 8) ^ 2 := by
    rw [dist_sq_eq]
    simp
  have hlt : (q 0 - 0) ^ 2 + (q 1 + s / 8) ^ 2 < 1 := by
    nlinarith [hdist, hq, dist_nonneg' q (pt 0 (-(s / 8)))]
  simp only [TTetromino, Cross, Set.mem_ofPred_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp h0').2]
  · rw [abs_lt]
    constructor <;> linarith [hq1.1, hq1.2]
  · by_contra h
    push Not at h
    have e0 : (s / 2) ^ 2 ≤ (q 0 - 0) ^ 2 := by
      have hm := mul_self_le_mul_self (show (0:ℝ) ≤ s / 2 by linarith) h.1
      nlinarith [hm, sq_abs (q 0)]
    have e1 : (3 * s / 8) ^ 2 ≤ (q 1 + s / 8) ^ 2 := by
      have h3 : (0:ℝ) ≤ 3 * s / 8 := by linarith
      have hle : 3 * s / 8 ≤ |q 1 + s / 8| := by
        rcases (le_abs).mp h.2 with hq | hq
        · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q 1 + s / 8)]
          linarith
        · rw [abs_of_nonpos (by linarith : q 1 + s / 8 ≤ 0)]
          linarith
      have hm := mul_self_le_mul_self h3 hle
      nlinarith [hm, sq_abs (q 1 + s / 8), sq_abs (3 * s / 8)]
    have hs2 := mul_self_le_mul_self (show (0:ℝ) ≤ 8 / 5 by norm_num) hs
    nlinarith [hlt, e0, e1, hs2]
  · linarith [hq1.2]

/-- A centre of a unit circle in the T-tetromino of side `s` forces `s ≥ 8/5`: the roof of the
arms, the floor of the stem and its two inner corners bound it. -/
lemma ttetromino_lower {s : ℝ} (P : Packing 1 (Circle 1) (TTetromino s)) : 8 / 5 ≤ s := by
  by_contra hcon
  push Not at hcon
  set c : ℝ² := P.embeddings 0 0 with hc
  have hmem : c ∈ TTetromino s := by
    have hm := mem_of_disk P 0 (by simp : ‖(0 : ℝ²)‖ < 1)
    simpa [hc] using hm
  have hout : ∀ q : ℝ², q ∉ TTetromino s → 1 ≤ dist c q := by
    intro q hq
    have hm := dist_ge_of_not_mem P 0 hq
    simpa [hc] using hm
  obtain ⟨⟨hx3, hy3, harm⟩, hytop⟩ := hmem
  have hspos : 0 < s := by
    have := abs_nonneg (c 0)
    linarith
  have hle2 : s ≤ 2 := by linarith
  -- the roof of the arms is at `y = s/2`
  have hroof : c 1 ≤ s / 2 - 1 := by
    have hq : pt (c 0) (s / 2) ∉ TTetromino s := by
      intro hm
      simp only [TTetromino, Cross, Set.mem_ofPred_eq, pt_zero, pt_one] at hm
      linarith [hm.2]
    have hh := sq_of_dist_ge (c := c) (x := c 0) (y := s / 2) (hout _ hq)
    rw [show (c 0 - c 0) ^ 2 + (c 1 - s / 2) ^ 2 = (c 1 - s / 2) ^ 2 by ring] at hh
    nlinarith [hh, hytop]
  -- the floor of the stem is at `y = -3s/2`
  have hfloor : -(3 * s / 2) + 1 ≤ c 1 := by
    have hsp3 : (0:ℝ) < 3 * s / 2 := by linarith
    have hq : pt (c 0) (-(3 * s / 2)) ∉ TTetromino s := by
      intro hm
      simp only [TTetromino, Cross, Set.mem_ofPred_eq, pt_zero, pt_one, abs_neg,
        abs_of_pos hsp3] at hm
      linarith [hm.1.2.1]
    have hh := sq_of_dist_ge (c := c) (x := c 0) (y := -(3 * s / 2)) (hout _ hq)
    rw [show (c 0 - c 0) ^ 2 + (c 1 - -(3 * s / 2)) ^ 2 = (c 1 + 3 * s / 2) ^ 2 by ring] at hh
    nlinarith [hh, (abs_lt.mp hy3).1]
  -- the walls of the arms are at `x = ±3s/2`
  have hwallr : c 0 ≤ 3 * s / 2 - 1 := by
    have hsp3 : (0:ℝ) < 3 * s / 2 := by linarith
    have hq : pt (3 * s / 2) (c 1) ∉ TTetromino s := by
      intro hm
      simp only [TTetromino, Cross, Set.mem_ofPred_eq, pt_zero, pt_one,
        abs_of_pos hsp3] at hm
      linarith [hm.1.1]
    have hh := sq_of_dist_ge (c := c) (x := 3 * s / 2) (y := c 1) (hout _ hq)
    rw [show (c 0 - 3 * s / 2) ^ 2 + (c 1 - c 1) ^ 2 = (c 0 - 3 * s / 2) ^ 2 by ring] at hh
    nlinarith [hh, (abs_lt.mp hx3).2]
  have hwalll : -(3 * s / 2) + 1 ≤ c 0 := by
    have hsp3 : (0:ℝ) < 3 * s / 2 := by linarith
    have hq : pt (-(3 * s / 2)) (c 1) ∉ TTetromino s := by
      intro hm
      simp only [TTetromino, Cross, Set.mem_ofPred_eq, pt_zero, pt_one, abs_neg,
        abs_of_pos hsp3] at hm
      linarith [hm.1.1]
    have hh := sq_of_dist_ge (c := c) (x := -(3 * s / 2)) (y := c 1) (hout _ hq)
    rw [show (c 0 - -(3 * s / 2)) ^ 2 + (c 1 - c 1) ^ 2 = (c 0 + 3 * s / 2) ^ 2 by ring] at hh
    nlinarith [hh, (abs_lt.mp hx3).1]
  -- the two inner corners of the stem are at `(±s/2, -s/2)`
  have hcorner : ∀ e : ℝ, (e = 1 ∨ e = -1) →
      1 ≤ (c 0 - e * (s / 2)) ^ 2 + (c 1 + s / 2) ^ 2 := by
    intro e he
    have hsp2 : (0:ℝ) < s / 2 := by linarith
    have hq : pt (e * (s / 2)) (-(s / 2)) ∉ TTetromino s := by
      intro hm
      rcases he with rfl | rfl <;>
        (simp only [TTetromino, Cross, Set.mem_ofPred_eq, pt_zero, pt_one, one_mul, neg_one_mul,
          abs_neg, abs_of_pos hsp2] at hm
         rcases hm.1.2.2 with h' | h' <;> linarith)
    have hh := sq_of_dist_ge (c := c) (x := e * (s / 2)) (y := -(s / 2)) (hout _ hq)
    rw [show (c 0 - e * (s / 2)) ^ 2 + (c 1 - -(s / 2)) ^ 2
      = (c 0 - e * (s / 2)) ^ 2 + (c 1 + s / 2) ^ 2 by ring] at hh
    exact hh
  have hstem : (c 1 + s / 2) ^ 2 ≤ (s - 1) ^ 2 := by
    apply sq_le_sq_of_abs_le
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 (c 0) with hc0 | hc0
  · have hh := hcorner 1 (Or.inl rfl)
    simp only [one_mul] at hh
    have hside : (c 0 - s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
      apply sq_le_sq_of_abs_le
      rw [abs_le]
      constructor <;> linarith
    have := eight_fifths_of_ineq hspos (by nlinarith [hh, hside, hstem])
    linarith
  · have hh := hcorner (-1) (Or.inr rfl)
    simp only [neg_one_mul] at hh
    have hside : (c 0 + s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
      apply sq_le_sq_of_abs_le
      rw [abs_le]
      constructor <;> linarith
    have := eight_fifths_of_ineq hspos (by nlinarith [hh, hside, hstem])
    linarith

theorem cirint_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (Circle 1) (TTetromino s))} (8 / 5) := by
  constructor
  · refine ⟨{ embeddings := fun _ => IsometryEquiv.addRight (pt 0 (-((8 / 5) / 8)))
              disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
              inside := fun _ => ?_ }⟩
    have hone : (((8 / 5) / 8 : ℝ)) = ((8:ℝ) / 5) / 8 := rfl
    simpa using disk_inside_ttetromino (le_refl (8 / 5 : ℝ))
  · intro s hs
    obtain ⟨P⟩ := hs
    exact ttetromino_lower P

end SquarePacking
