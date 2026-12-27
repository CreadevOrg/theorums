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
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

set_option maxHeartbeats 1000000

noncomputable section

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

/-! ### From centres to a packing and back -/

/-- A unit circle at `c` lies in `Square s` when `c` is one inside every side. -/
lemma disk_inside_square {s : ℝ} {c : ℝ²}
    (h1 : 1 ≤ c 0) (h2 : c 0 ≤ s - 1) (h3 : 1 ≤ c 1) (h4 : c 1 ≤ s - 1) :
    IsometryEquiv.addRight c '' Circle 1 ⊆ Square s := by
  intro q hq
  rw [image_circle_one] at hq
  simp only [Set.mem_ofPred_eq, IsometryEquiv.addRight_apply, zero_add] at hq
  obtain ⟨hx, hy⟩ := coord_abs_le_dist q c
  have hx' : |q 0 - c 0| < 1 := lt_of_le_of_lt hx hq
  have hy' : |q 1 - c 1| < 1 := lt_of_le_of_lt hy hq
  simp only [Square, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [(abs_lt.mp hx').1]
  · linarith [(abs_lt.mp hx').2]
  · linarith [(abs_lt.mp hy').1]
  · linarith [(abs_lt.mp hy').2]

/-- A packing built from centres that are one inside and two apart. -/
lemma packing_of_centres {n : ℕ} {s : ℝ} (c : Fin n → ℝ²)
    (hin : ∀ i, 1 ≤ c i 0 ∧ c i 0 ≤ s - 1 ∧ 1 ≤ c i 1 ∧ c i 1 ≤ s - 1)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) :
    Nonempty (Packing n (Circle 1) (Square s)) :=
  ⟨{ embeddings := fun i => IsometryEquiv.addRight (c i)
     disjoint := fun i j hij => shift_disjoint (hsep i j hij)
     inside := fun i => disk_inside_square (hin i).1 (hin i).2.1 (hin i).2.2.1 (hin i).2.2.2 }⟩

/-- A point less than one from the centre of a packed circle is inside the square. -/
lemma shift_mem {n : ℕ} {s : ℝ} (P : Packing n (Circle 1) (Square s)) (i : Fin n)
    (v : ℝ²) (hv : ‖v‖ < 1) : P.embeddings i 0 + v ∈ Square s := by
  apply P.inside i
  rw [image_circle_one]
  show dist (P.embeddings i 0 + v) (P.embeddings i 0) < 1
  rw [dist_eq_norm, show P.embeddings i 0 + v - P.embeddings i 0 = v by abel]
  exact hv

/-- Every centre of a packing is one inside every side of the square. -/
lemma centre_coord_bounds {n : ℕ} {s : ℝ} (P : Packing n (Circle 1) (Square s)) (i : Fin n) :
    1 ≤ P.embeddings i 0 0 ∧ P.embeddings i 0 0 ≤ s - 1 ∧
    1 ≤ P.embeddings i 0 1 ∧ P.embeddings i 0 1 ≤ s - 1 := by
  -- the centre itself is inside the square
  have hinside : 0 < P.embeddings i 0 0 ∧ P.embeddings i 0 0 < s ∧
      0 < P.embeddings i 0 1 ∧ P.embeddings i 0 1 < s := by
    have h := shift_mem P i 0 (by simpa using (by norm_num : (0:ℝ) < 1))
    simpa only [Square, Set.mem_ofPred_eq, PiLp.add_apply, add_zero] using h
  have hx0 : 1 ≤ P.embeddings i 0 0 := by
    by_contra h
    push Not at h
    set e := (P.embeddings i 0 0 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hinside.1]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt (-e) 0) (by
      rw [norm_pt_x, abs_neg, abs_of_pos hepos]
      exact helt)
    simp only [Square, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, add_zero] at hmem
    linarith [hmem.1]
  have hx1 : P.embeddings i 0 0 ≤ s - 1 := by
    by_contra h
    push Not at h
    set e := (s - P.embeddings i 0 0 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hinside.2.1]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt e 0) (by
      rw [norm_pt_x, abs_of_pos hepos]
      exact helt)
    simp only [Square, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, add_zero] at hmem
    linarith [hmem.2.1]
  have hy0 : 1 ≤ P.embeddings i 0 1 := by
    by_contra h
    push Not at h
    set e := (P.embeddings i 0 1 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hinside.2.2.1]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt 0 (-e)) (by
      rw [norm_pt_y, abs_neg, abs_of_pos hepos]
      exact helt)
    simp only [Square, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, zero_add] at hmem
    linarith [hmem.2.2.1]
  have hy1 : P.embeddings i 0 1 ≤ s - 1 := by
    by_contra h
    push Not at h
    set e := (s - P.embeddings i 0 1 + 1) / 2 with he
    have hepos : 0 < e := by rw [he]; linarith [hinside.2.2.2]
    have helt : e < 1 := by rw [he]; linarith
    have hmem := shift_mem P i (pt 0 e) (by
      rw [norm_pt_y, abs_of_pos hepos]
      exact helt)
    simp only [Square, Set.mem_ofPred_eq, PiLp.add_apply, pt_zero, pt_one, zero_add] at hmem
    linarith [hmem.2.2.2]
  exact ⟨hx0, hx1, hy0, hy1⟩

/-- The centres of a packing: one inside every side, two apart. -/
lemma centres_of_packing {n : ℕ} {s : ℝ} (P : Packing n (Circle 1) (Square s)) :
    (∀ i, 1 ≤ P.embeddings i 0 0 ∧ P.embeddings i 0 0 ≤ s - 1 ∧
      1 ≤ P.embeddings i 0 1 ∧ P.embeddings i 0 1 ≤ s - 1) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (P.embeddings i 0) (P.embeddings j 0) :=
  ⟨fun i => centre_coord_bounds P i, fun i j hij => centres_apart (P.disjoint hij)⟩





lemma corridor (M b1 b2 c1 c2 : ℝ)
    (hM2 : M < 2)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hb1M : b1 ≤ M) (hb2M : b2 ≤ M) (hc1M : c1 ≤ M) (hc2M : c2 ≤ M)
    (hB : 4 ≤ b1 ^ 2 + b2 ^ 2) (hC : 4 ≤ c1 ^ 2 + c2 ^ 2)
    (hBC : 4 ≤ (b1 - c1) ^ 2 + (b2 - c2) ^ 2) :
    (√2 + √6) / 2 ≤ M := by
  have hM0 : 0 ≤ M := le_trans hb1 hb1M
  have h4M : (0:ℝ) ≤ 4 - M ^ 2 := by nlinarith
  set s := Real.sqrt (4 - M ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 - M ^ 2 := Real.sq_sqrt h4M
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → 4 ≤ a ^ 2 + b ^ 2 → s ≤ b := by
    intro a b ha haM hb hbM hab
    have hsq : s ^ 2 ≤ b ^ 2 := by nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hB' : 4 ≤ b2 ^ 2 + b1 ^ 2 := by linarith
  have hC' : 4 ≤ c2 ^ 2 + c1 ^ 2 := by linarith
  have hbs : s ≤ b1 := key b2 b1 hb2 hb2M hb1 hb1M hB'
  have hbs2 : s ≤ b2 := key b1 b2 hb1 hb1M hb2 hb2M hB
  have hcs : s ≤ c1 := key c2 c1 hc2 hc2M hc1 hc1M hC'
  have hcs2 : s ≤ c2 := key c1 c2 hc1 hc1M hc2 hc2M hC
  have hMs : 0 ≤ M - s := by linarith
  have h1 : |b1 - c1| ≤ M - s := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |b2 - c2| ≤ M - s := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : (b1 - c1) ^ 2 ≤ (M - s) ^ 2 := by
    have ha := (abs_le.mp h1).1
    have hb := (abs_le.mp h1).2
    nlinarith [ha, hb, hMs]
  have h5 : (b2 - c2) ^ 2 ≤ (M - s) ^ 2 := by
    have ha := (abs_le.mp h2).1
    have hb := (abs_le.mp h2).2
    nlinarith [ha, hb, hMs]
  have hD : 2 ≤ (M - s) ^ 2 := by linarith
  have hs2' : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : √2 ≤ M - s := by
    by_contra hcon
    push_neg at hcon
    nlinarith [hs2']
  have hM2' : 2 ≤ M ^ 2 := by nlinarith [hroot, hs2', Real.sqrt_nonneg 2]
  have hMs1 : M * s ≤ 1 := by nlinarith [hD, hs2]
  have hprod : 0 ≤ M * s := by positivity
  have hsq1 : (M * s) ^ 2 ≤ 1 := by
    have : M * s * (M * s) ≤ 1 * 1 := mul_self_le_mul_self hprod hMs1
    nlinarith [this]
  have hu : M ^ 2 * (4 - M ^ 2) ≤ 1 := by nlinarith [hsq1, hs2]
  have h3s : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0:ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hb : (2 - √3) * (2 + √3) = 1 := by nlinarith [h3s]
  have hsmall : (0:ℝ) < M ^ 2 - (2 - √3) := by nlinarith [hM2', h3s, h3pos]
  have hexp : (M ^ 2 - (2 + √3)) * (M ^ 2 - (2 - √3))
      = M ^ 2 * M ^ 2 - 4 * M ^ 2 + (2 - √3) * (2 + √3) := by ring
  have hfac : (M ^ 2 - (2 + √3)) * (M ^ 2 - (2 - √3)) = 1 - M ^ 2 * (4 - M ^ 2) := by
    rw [hexp, hb]; ring
  have hbig : 0 ≤ M ^ 2 - (2 + √3) := by nlinarith [hu, hsmall, hfac]
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h4s : (√4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h12 : (√2 : ℝ) * √6 = 2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (2 * 6 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4s]
  have hexpand : ((√2 + √6) / 2) ^ 2 = ((√2) ^ 2 + 2 * (√2 * √6) + (√6) ^ 2) / 4 := by ring
  have hc2 : ((√2 + √6) / 2) ^ 2 = 2 + √3 := by
    rw [hexpand, hs2', h6, h12]
    ring
  have hcpos : (0:ℝ) ≤ (√2 + √6) / 2 := by positivity
  by_contra hcon
  push_neg at hcon
  have hlt : M ^ 2 < ((√2 + √6) / 2) ^ 2 := by
    rw [sq_lt_sq]
    rwa [abs_of_nonneg hM0, abs_of_nonneg hcpos]
  rw [hc2] at hlt
  linarith

/-! ### Three points pairwise apart in a square -/

/-- Three points in `[0, w] x [0, w]`, pairwise at distance at least two, need `w` at least
`(sqrt 2 + sqrt 6) / 2`: one of them sits at a corner of their bounding box, and the other two
then lie in the far half of the box, two apart. -/
lemma three_in_square {w : ℝ} (hw : w < 2) (x y : Fin 3 → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxw : ∀ i, x i ≤ w)
    (hy0 : ∀ i, 0 ≤ y i) (hyw : ∀ i, y i ≤ w)
    (hsep : ∀ i j, i ≠ j → 4 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) :
    (√2 + √6) / 2 ≤ w := by
  have hw0 : 0 ≤ w := le_trans (hx0 0) (hxw 0)
  obtain ⟨i1, hi1⟩ : ∃ i, ∀ j, x i ≤ x j := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => x i) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  obtain ⟨i2, hi2⟩ : ∃ i, ∀ j, x j ≤ x i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => x i) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  obtain ⟨i3, hi3⟩ : ∃ i, ∀ j, y i ≤ y j := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => y i) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  obtain ⟨i4, hi4⟩ : ∃ i, ∀ j, y j ≤ y i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => y i) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  have hpig : i1 = i2 ∨ i1 = i3 ∨ i1 = i4 ∨ i2 = i3 ∨ i2 = i4 ∨ i3 = i4 := by
    fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;> simp_all
  -- two points pairwise apart in an interval of length `w` force `w >= 2`
  have flat : ∀ a b c : ℝ, 0 ≤ a → a ≤ w → 0 ≤ b → b ≤ w → 0 ≤ c → c ≤ w →
      4 ≤ (a - b) ^ 2 → 4 ≤ (b - c) ^ 2 → 4 ≤ (a - c) ^ 2 → 2 ≤ w := by
    intro a b c ha haw hb hbw hc hcw hab hbc hac
    have e1 : (a - b) ^ 2 ≤ w ^ 2 := by nlinarith [sq_abs (a - b), haw, hbw, ha, hb]
    have e2 : (b - c) ^ 2 ≤ w ^ 2 := by nlinarith [sq_abs (b - c), hbw, hcw, hb, hc]
    have e3 : (a - c) ^ 2 ≤ w ^ 2 := by nlinarith [sq_abs (a - c), haw, hcw, ha, hc]
    have e4 : 4 ≤ w ^ 2 := by nlinarith [e1, e2, e3, hab, hbc, hac]
    by_contra hcon
    push_neg at hcon
    nlinarith [e4, hcon, hw0]
  have corner : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∀ t, x i ≤ x t ∧ y i ≤ y t) → 4 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2 →
      4 ≤ (x k - x i) ^ 2 + (y k - y i) ^ 2 →
      4 ≤ (x j - x k) ^ 2 + (y j - y k) ^ 2 → (√2 + √6) / 2 ≤ w := by
    intro i j k hij hik hjk hc hA hB hAB
    refine corridor w (x j - x i) (y j - y i) (x k - x i) (y k - y i) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · linarith [(hc j).1]
    · linarith [(hc j).2]
    · linarith [(hc k).1]
    · linarith [(hc k).2]
    · linarith [(hc j).1, hxw j, hx0 i]
    · linarith [(hc j).2, hyw j, hy0 i]
    · linarith [(hc k).1, hxw k, hx0 i]
    · linarith [(hc k).2, hyw k, hy0 i]
    · linarith [hA]
    · linarith [hB]
    · linarith [hAB]
  have corner_r : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∀ t, x j ≤ x t ∧ y t ≤ y j) → 4 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2 →
      4 ≤ (x k - x j) ^ 2 + (y k - y j) ^ 2 →
      4 ≤ (x i - x k) ^ 2 + (y i - y k) ^ 2 → (√2 + √6) / 2 ≤ w := by
    intro i j k hij hik hjk hc hA hB hAB
    refine corridor w (x i - x j) (y j - y i) (x k - x j) (y j - y k) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · linarith [(hc i).1]
    · linarith [(hc i).2]
    · linarith [(hc k).1]
    · linarith [(hc k).2]
    · linarith [(hc i).1, hxw i, hx0 j]
    · linarith [(hc i).2, hyw j, hy0 i]
    · linarith [(hc k).1, hxw k, hx0 j]
    · linarith [(hc k).2, hyw j, hy0 k]
    · nlinarith [hA]
    · nlinarith [hB]
    · nlinarith [hAB]
  have corner_l : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∀ t, x t ≤ x j ∧ y j ≤ y t) → 4 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2 →
      4 ≤ (x k - x j) ^ 2 + (y k - y j) ^ 2 →
      4 ≤ (x i - x k) ^ 2 + (y i - y k) ^ 2 → (√2 + √6) / 2 ≤ w := by
    intro i j k hij hik hjk hc hA hB hAB
    refine corridor w (x j - x i) (y i - y j) (x j - x k) (y k - y j) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · linarith [(hc i).1]
    · linarith [(hc i).2]
    · linarith [(hc k).1]
    · linarith [(hc k).2]
    · linarith [(hc i).1, hxw j, hx0 i]
    · linarith [(hc i).2, hyw i, hy0 j]
    · linarith [(hc k).1, hxw j, hx0 k]
    · linarith [(hc k).2, hyw k, hy0 j]
    · nlinarith [hA]
    · nlinarith [hB]
    · nlinarith [hAB]
  have corner_rr : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∀ t, x t ≤ x i ∧ y t ≤ y i) → 4 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2 →
      4 ≤ (x k - x i) ^ 2 + (y k - y i) ^ 2 →
      4 ≤ (x j - x k) ^ 2 + (y j - y k) ^ 2 → (√2 + √6) / 2 ≤ w := by
    intro i j k hij hik hjk hc hA hB hAB
    refine corridor w (x i - x j) (y i - y j) (x i - x k) (y i - y k) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · linarith [(hc j).1]
    · linarith [(hc j).2]
    · linarith [(hc k).1]
    · linarith [(hc k).2]
    · linarith [(hc j).1, hxw i, hx0 j]
    · linarith [(hc j).2, hyw i, hy0 j]
    · linarith [(hc k).1, hxw i, hx0 k]
    · linarith [(hc k).2, hyw i, hy0 k]
    · nlinarith [hA]
    · nlinarith [hB]
    · nlinarith [hAB]
  rcases hpig with h | h | h | h | h | h
  · -- all x equal, so the points are spread along y
    subst h
    have hall : ∀ t, x t = x i1 := fun t => le_antisymm (hi2 t) (hi1 t)
    have hxy : ∀ t u : Fin 3, t ≠ u → 4 ≤ (y t - y u) ^ 2 := by
      intro t u htu
      have := hsep t u htu
      rw [hall t, hall u] at this
      simpa using this
    have h2 : 2 ≤ w := flat (y 0) (y 1) (y 2) (hy0 0) (hyw 0) (hy0 1) (hyw 1) (hy0 2) (hyw 2)
      (hxy 0 1 (by decide)) (hxy 1 2 (by decide)) (hxy 0 2 (by decide))
    linarith
  · -- the south-west corner
    subst h
    fin_cases i1
    · exact corner 0 1 2 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi3 t⟩)
        (hsep 1 0 (by decide)) (hsep 2 0 (by decide)) (hsep 1 2 (by decide))
    · exact corner 1 0 2 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi3 t⟩)
        (hsep 0 1 (by decide)) (hsep 2 1 (by decide)) (hsep 0 2 (by decide))
    · exact corner 2 0 1 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi3 t⟩)
        (hsep 0 2 (by decide)) (hsep 1 2 (by decide)) (hsep 0 1 (by decide))
  · -- the north-west corner, the corner point second
    subst h
    fin_cases i1
    · exact corner_r 1 0 2 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi4 t⟩)
        (hsep 1 0 (by decide)) (hsep 2 0 (by decide)) (hsep 1 2 (by decide))
    · exact corner_r 0 1 2 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi4 t⟩)
        (hsep 0 1 (by decide)) (hsep 2 1 (by decide)) (hsep 0 2 (by decide))
    · exact corner_r 0 2 1 (by decide) (by decide) (by decide) (fun t => ⟨hi1 t, hi4 t⟩)
        (hsep 0 2 (by decide)) (hsep 1 2 (by decide)) (hsep 0 1 (by decide))
  · -- the south-east corner, the corner point second
    subst h
    fin_cases i2
    · exact corner_l 1 0 2 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi3 t⟩)
        (hsep 1 0 (by decide)) (hsep 2 0 (by decide)) (hsep 1 2 (by decide))
    · exact corner_l 0 1 2 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi3 t⟩)
        (hsep 0 1 (by decide)) (hsep 2 1 (by decide)) (hsep 0 2 (by decide))
    · exact corner_l 0 2 1 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi3 t⟩)
        (hsep 0 2 (by decide)) (hsep 1 2 (by decide)) (hsep 0 1 (by decide))
  · -- the north-east corner
    subst h
    fin_cases i2
    · exact corner_rr 0 1 2 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi4 t⟩)
        (hsep 1 0 (by decide)) (hsep 2 0 (by decide)) (hsep 1 2 (by decide))
    · exact corner_rr 1 0 2 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi4 t⟩)
        (hsep 0 1 (by decide)) (hsep 2 1 (by decide)) (hsep 0 2 (by decide))
    · exact corner_rr 2 0 1 (by decide) (by decide) (by decide) (fun t => ⟨hi2 t, hi4 t⟩)
        (hsep 0 2 (by decide)) (hsep 1 2 (by decide)) (hsep 0 1 (by decide))
  · -- all y equal, so the points are spread along x
    subst h
    have hall : ∀ t, y t = y i3 := fun t => le_antisymm (hi4 t) (hi3 t)
    have hxy : ∀ t u : Fin 3, t ≠ u → 4 ≤ (x t - x u) ^ 2 := by
      intro t u htu
      have := hsep t u htu
      rw [hall t, hall u] at this
      simpa using this
    have h2 : 2 ≤ w := flat (x 0) (x 1) (x 2) (hx0 0) (hxw 0) (hx0 1) (hxw 1) (hx0 2) (hxw 2)
      (hxy 0 1 (by decide)) (hxy 1 2 (by decide)) (hxy 0 2 (by decide))
    linarith

lemma two_le_of_sq {d : ℝ} (h : d ^ 2 = 4) (h0 : 0 ≤ d) : 2 ≤ d := by nlinarith

lemma r2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma r6sq : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
/-- `1 / sqrt 2 = sqrt 2 / 2` -/
lemma inv_r2 : (1 : ℝ) / √2 = √2 / 2 := by
  field_simp
  nlinarith [r2sq]

/-- `(sqrt 2 + sqrt 6) / 2` is at least `0` and below `2`. -/
lemma c_bounds : (0:ℝ) ≤ (√2 + √6) / 2 ∧ (√2 + √6) / 2 < 2 := by
  constructor
  · positivity
  · by_contra h
    push_neg at h
    nlinarith [r2sq, r6sq, Real.sqrt_nonneg 2, Real.sqrt_nonneg 6,
      mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 6)]

theorem cirinsqu_3_lower_bound :
    (2 + 1 / √2 + √6 / 2) ∈
      lowerBounds {s : ℝ | Nonempty (Packing 3 (Circle 1) (Square s))} := by
  intro s hs'
  obtain ⟨P⟩ := hs'
  rw [show (2 + 1 / √2 + √6 / 2 : ℝ) = 2 + (√2 + √6) / 2 by rw [inv_r2]; ring]
  by_contra hlt
  push_neg at hlt
  obtain ⟨hb, hsep⟩ := centres_of_packing P
  have hw2 : s - 2 < 2 := by
    have := c_bounds.2
    linarith
  have hmain := three_in_square hw2 (fun i => P.embeddings i 0 0 - 1) (fun i => P.embeddings i 0 1 - 1)
    (fun i => by linarith [(hb i).1])
    (fun i => by linarith [(hb i).2.1])
    (fun i => by linarith [(hb i).2.2.1])
    (fun i => by linarith [(hb i).2.2.2])
    (fun i j hij => by
      have h := hsep i j hij
      have hsq := dist_sq_eq ((P.embeddings i) 0) ((P.embeddings j) 0)
      nlinarith [h, hsq, dist_nonneg (x := (P.embeddings i) 0) (y := (P.embeddings j) 0)])
  linarith

/-! ### The arrangement -/

/-- the centres: `A` at the corner, `B` and `C` two away at fifteen degrees -/
noncomputable def tri3sq (i : Fin 3) : ℝ² :=
  match i with
  | 0 => pt 1 1
  | 1 => pt (1 + (√2 + √6) / 2) (1 + (√6 - √2) / 2)
  | 2 => pt (1 + (√6 - √2) / 2) (1 + (√2 + √6) / 2)

lemma tri3sq_sep (i j : Fin 3) (hij : i ≠ j) : 2 ≤ dist (tri3sq i) (tri3sq j) := by
  have h12 : ((√2 : ℝ) * √6) ^ 2 = 12 := by
    rw [mul_pow]
    nlinarith [r2sq, r6sq]
  have hsq : dist (tri3sq i) (tri3sq j) ^ 2 = 4 := by
    rw [dist_sq_eq]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [tri3sq, pt]; nlinarith [r2sq, r6sq, h12])
  exact two_le_of_sq hsq dist_nonneg

lemma tri3sq_in : ∀ i, 1 ≤ (tri3sq i) 0 ∧ (tri3sq i) 0 ≤ (2 + 1 / √2 + √6 / 2) - 1 ∧
    1 ≤ (tri3sq i) 1 ∧ (tri3sq i) 1 ≤ (2 + 1 / √2 + √6 / 2) - 1 := by
  have hge : (0:ℝ) ≤ (√6 - √2) / 2 := by
    nlinarith [r6sq, r2sq, Real.sqrt_nonneg 2, Real.sqrt_nonneg 6,
      mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 6)]
  have hc0 : (0:ℝ) ≤ (√2 + √6) / 2 := by positivity
  have hle : (√6 - √2) / 2 ≤ (√2 + √6) / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs : (2 + 1 / √2 + √6 / 2 : ℝ) - 1 = 1 + (√2 + √6) / 2 := by
    rw [inv_r2]; ring
  intro i
  fin_cases i <;> simp only [tri3sq, pt_zero, pt_one] <;> rw [hs] <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cirinsqu_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (Circle 1) (Square s))} (2 + 1 / √2 + √6 / 2) := by
  constructor
  · exact packing_of_centres tri3sq tri3sq_in tri3sq_sep
  · exact cirinsqu_3_lower_bound

end SquarePacking
