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

/-! ### The L-tromino: bounds on a single centre -/

/-- **A single centre of the L-tromino.** Either the side is at least two, or the centre lies in
`[1, s] ^ 2`.  The two outer walls give the lower bounds, and the removed corner together with the
far wall of the arm gives the upper ones. -/
lemma ltromino_centre_bound {s : ℝ} {c : ℝ²} (hin : c ∈ LTromino s)
    (hout : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist c q) :
    2 ≤ s ∨ (1 ≤ c 0 ∧ c 0 ≤ s ∧ 1 ≤ c 1 ∧ c 1 ≤ s) := by
  obtain ⟨h0, h0', h1, h1', hrem⟩ := hin
  have hspos : 0 < s := by linarith
  have w0 : 1 ≤ c 0 := by
    have hq : pt 0 (c 1) ∉ LTromino s := by
      intro hmem
      simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem
      exact absurd hmem.1 (lt_irrefl (0 : ℝ))
    have h := sq_of_dist_ge (hout _ hq)
    have h2 : (1:ℝ) ≤ c 0 ^ 2 := by simpa using h
    nlinarith [h2, h0]
  have w1 : 1 ≤ c 1 := by
    have hq : pt (c 0) 0 ∉ LTromino s := by
      intro hmem
      simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem
      exact absurd hmem.2.2.1 (lt_irrefl (0 : ℝ))
    have h := sq_of_dist_ge (hout _ hq)
    have h2 : (1:ℝ) ≤ c 1 ^ 2 := by simpa using h
    nlinarith [h2, h1]
  by_cases hc0 : c 0 < s
  · by_cases hc1 : c 1 < s
    · exact Or.inr ⟨w0, le_of_lt hc0, w1, le_of_lt hc1⟩
    · have hc1s : s ≤ c 1 := not_lt.mp hc1
      left
      have hq : pt s (c 1) ∉ LTromino s := by
        intro hmem
        simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem
        rcases hmem.2.2.2.2 with h | h <;> linarith
      have ht : (1:ℝ) ≤ (c 0 - s) ^ 2 := by
        have h := sq_of_dist_ge (hout _ hq)
        simpa using h
      have hneg : c 0 - s < 0 := by linarith
      have hb : 1 ≤ s - c 0 := by
        have h1' : (1:ℝ) ≤ |c 0 - s| := by
          have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 0 - s) ^ 2 by linarith)
          simpa using this
        rw [abs_of_neg hneg] at h1'
        linarith
      linarith
  · have hc0s : s ≤ c 0 := not_lt.mp hc0
    left
    have hq : pt (c 0) s ∉ LTromino s := by
      intro hmem
      simp only [LTromino, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem
      rcases hmem.2.2.2.2 with h | h <;> linarith
    have ht : (1:ℝ) ≤ (c 1 - s) ^ 2 := by
      have h := sq_of_dist_ge (hout _ hq)
      simpa using h
    have hc1s : c 1 < s := by
      rcases hrem with h | h
      · linarith
      · exact h
    have hneg : c 1 - s < 0 := by linarith
    have hb : 1 ≤ s - c 1 := by
      have h1' : (1:ℝ) ≤ |c 1 - s| := by
        have := sq_le_sq.mp (show (1:ℝ) ^ 2 ≤ (c 1 - s) ^ 2 by linarith)
        simpa using this
      rw [abs_of_neg hneg] at h1'
      linarith
    linarith

/-- **Two centres of the L-tromino.** Two points of the erosion at distance two force `s ≥ 2`:
below the value the centres are confined to a square of side `s - 1 < 1`. -/
lemma ltromino_two {s : ℝ} {x y : ℝ²} (hx : x ∈ LTromino s)
    (hxo : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist x q) (hy : y ∈ LTromino s)
    (hyo : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist y q) (hd : 2 ≤ dist x y) : 2 ≤ s := by
  rcases ltromino_centre_bound hx hxo with h | ⟨hx0, hx0', hx1, hx1'⟩
  · exact h
  rcases ltromino_centre_bound hy hyo with h | ⟨hy0, hy0', hy1, hy1'⟩
  · exact h
  have e0 : |x 0 - y 0| ≤ s - 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have e1 : |x 1 - y 1| ≤ s - 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hd2 : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := dist_sq_eq x y
  have hA : (x 0 - y 0) ^ 2 ≤ (s - 1) ^ 2 := sq_le_sq_of_abs_le e0
  have hB : (x 1 - y 1) ^ 2 ≤ (s - 1) ^ 2 := sq_le_sq_of_abs_le e1
  have h4 : (2:ℝ) ^ 2 ≤ 2 * (s - 1) ^ 2 := by nlinarith [hd, hd2, hA, hB]
  have hspos : 0 < s := by nlinarith [hy0]
  by_contra hlt
  push Not at hlt
  have hneg : s * (s - 2) < 0 := mul_neg_of_pos_of_neg hspos (by linarith)
  nlinarith [h4, hneg]

/-! ### The arrangement at side two -/

/-- Two unit disks fit in the L-tromino of side two: one in the corner square, one out in the
bottom arm. -/
lemma disk_pt_subset_l_two {a : ℝ} (ha : a = 1 ∨ a = 3) :
    {q : ℝ² | dist q (pt a 1) < 1} ⊆ LTromino 2 := by
  intro q hq
  have hq' : dist q (pt a 1) < 1 := hq
  have hsq : dist q (pt a 1) ^ 2 = (q 0 - a) ^ 2 + (q 1 - 1) ^ 2 := by
    rw [dist_sq_eq]
    simp
  have hd2 : dist q (pt a 1) ^ 2 < 1 := by
    nlinarith [hq', dist_nonneg' q (pt a 1)]
  have hq1 : (q 1 - 1) ^ 2 < 1 := by nlinarith [hsq, hd2, sq_nonneg (q 0 - a)]
  have hq0 : (q 0 - a) ^ 2 < 1 := by nlinarith [hsq, hd2, sq_nonneg (q 1 - 1)]
  have h1 : |q 1 - 1| < 1 := abs_lt_one_of_sq_lt_one hq1
  have h0 : |q 0 - a| < 1 := abs_lt_one_of_sq_lt_one hq0
  have hb1 : 0 < q 1 := by
    have := neg_abs_le (q 1 - 1)
    linarith
  have hb2 : q 1 < 2 := by
    have := le_abs_self (q 1 - 1)
    linarith
  have hb0 : 0 < q 0 := by
    have := neg_abs_le (q 0 - a)
    rcases ha with rfl | rfl <;> linarith
  have hb3 : q 0 < 2 * 2 := by
    have := le_abs_self (q 0 - a)
    rcases ha with rfl | rfl <;> linarith
  have hrem : q 0 < 2 ∨ q 1 < 2 := by
    rcases ha with rfl | rfl
    · left; have := le_abs_self (q 0 - 1); linarith
    · right; exact hb2
  rw [LTromino, Set.mem_ofPred_eq]
  exact ⟨hb0, hb3, hb1, by linarith, hrem⟩

theorem cirinl_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (LTromino s))} 2 := by
  constructor
  · refine ⟨⟨fun i => IsometryEquiv.addRight (Fin.cases (pt 1 1) (fun _ => pt 3 1) i),
      ?_, ?_⟩⟩
    · intro i j hij
      have htwo : 2 ≤ dist (pt 1 1) (pt 3 1) := by
        have h : dist (pt 1 1) (pt 3 1) ^ 2 = 4 := by
          rw [dist_sq_eq]
          norm_num
        nlinarith [h, dist_nonneg' (pt 1 1) (pt 3 1)]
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
        exact disk_pt_subset_l_two (Or.inl rfl)
      · simp only [IsometryEquiv.addRight_apply, zero_add]
        exact disk_pt_subset_l_two (Or.inr rfl)
  · intro s hs
    obtain ⟨P⟩ := hs
    have hxin : P.embeddings 0 0 ∈ LTromino s := by
      have h := mem_of_disk P 0 (by simp : ‖(0 : ℝ²)‖ < 1)
      simpa using h
    have hyin : P.embeddings 1 0 ∈ LTromino s := by
      have h := mem_of_disk P 1 (by simp : ‖(0 : ℝ²)‖ < 1)
      simpa using h
    have hxout : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist (P.embeddings 0 0) q := by
      intro q hq
      exact dist_ge_of_not_mem P 0 hq
    have hyout : ∀ q : ℝ², q ∉ LTromino s → 1 ≤ dist (P.embeddings 1 0) q := by
      intro q hq
      exact dist_ge_of_not_mem P 1 hq
    have hsep : 2 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) :=
      centres_apart (P.disjoint (by decide : (0 : Fin 2) ≠ 1))
    exact ltromino_two hxin hxout hyin hyout hsep

end SquarePacking


