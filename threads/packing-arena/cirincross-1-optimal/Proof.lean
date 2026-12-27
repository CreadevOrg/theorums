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


/-- `√2 ≤ s` from `2 ≤ s ^ 2` and `0 < s`. -/
lemma sqrt_two_le_of_sq {s : ℝ} (hs : 0 < s) (h : 2 ≤ s ^ 2) : Real.sqrt 2 ≤ s := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [h2, h, hpos, hs, sq_nonneg (s - Real.sqrt 2), sq_nonneg (s + Real.sqrt 2)]

/-- A number closer to the corner than the side is no further from the far corner:
`(a - t) ^ 2 ≤ t ^ 2` for `0 ≤ a` and `|a| < t`. -/
lemma sq_shift_le {a t : ℝ} (ha : |a| < t) (ha0 : 0 ≤ a) : (a - t) ^ 2 ≤ t ^ 2 := by
  have h := mul_nonneg ha0 (show (0:ℝ) ≤ t - a by linarith [(abs_lt.mp ha).2])
  nlinarith [h]

/-- The same on the other side: `(a + t) ^ 2 ≤ t ^ 2` for `a ≤ 0` and `|a| < t`. -/
lemma sq_shift_le_neg {a t : ℝ} (ha : |a| < t) (ha0 : a ≤ 0) : (a + t) ^ 2 ≤ t ^ 2 := by
  have h := mul_nonpos_of_nonpos_of_nonneg ha0
    (show (0:ℝ) ≤ a + t by linarith [(abs_lt.mp ha).1])
  nlinarith [h]

/-- The unit circle fits in the cross of side `√2`: the origin is `1/√2` from each of the four
inner corners, and further than that from the outer border. -/
lemma circle_subset_cross {s : ℝ} (hs : Real.sqrt 2 ≤ s) : Circle 1 ⊆ Cross s := by
  intro p hp
  simp only [Circle, Set.mem_ofPred_eq] at hp
  have hone : ((1:ℝ≥0):ℝ) ^ 2 = 1 := by norm_num
  have hp : p 0 ^ 2 + p 1 ^ 2 < 1 := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : (0:ℝ) < s := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  have h1s : (1:ℝ) ≤ s := by nlinarith [hs2, hs, Real.sqrt_nonneg 2]
  simp only [Cross, Set.mem_ofPred_eq]
  have hp0 : p 0 ^ 2 < 1 := by nlinarith [sq_nonneg (p 1)]
  have hp1 : p 1 ^ 2 < 1 := by nlinarith [sq_nonneg (p 0)]
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_lt_one_of_sq_lt_one hp0
    linarith
  · have h := abs_lt_one_of_sq_lt_one hp1
    linarith
  · by_contra h
    push Not at h
    have h0 : (s / 2) ^ 2 ≤ p 0 ^ 2 := by
      have hm := mul_self_le_mul_self (show (0:ℝ) ≤ s / 2 by linarith) h.1
      nlinarith [hm, sq_abs (p 0)]
    have h1 : (s / 2) ^ 2 ≤ p 1 ^ 2 := by
      have hm := mul_self_le_mul_self (show (0:ℝ) ≤ s / 2 by linarith) h.2
      nlinarith [hm, sq_abs (p 1)]
    nlinarith [hs2, hs, h0, h1, hp, Real.sqrt_nonneg 2,
      sq_nonneg (s / 2 - Real.sqrt 2 / 2)]

/-- A centre of a unit circle in the cross of side `s` forces `s ≥ √2`: the four inner corners
are outside the cross, and one arm always contains the centre. -/
lemma cross_lower {s : ℝ} (P : Packing 1 (Circle 1) (Cross s)) : Real.sqrt 2 ≤ s := by
  set c : ℝ² := P.embeddings 0 0 with hc
  have hmem : c ∈ Cross s := by
    have h := mem_of_disk P 0 (by simp : ‖(0 : ℝ²)‖ < 1)
    simpa [hc] using h
  have hout : ∀ q : ℝ², q ∉ Cross s → 1 ≤ dist c q := by
    intro q hq
    have h := dist_ge_of_not_mem P 0 hq
    simpa [hc] using h
  obtain ⟨hc3x, hc3y, harm⟩ := hmem
  have hspos : 0 < s := by
    have h := abs_nonneg (c 0)
    linarith
  have hspos2 : (0:ℝ) < s / 2 := by linarith
  -- the four inner corners of the cross are outside it
  have hcorner : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
      1 ≤ (c 0 - σ * (s / 2)) ^ 2 + (c 1 - τ * (s / 2)) ^ 2 := by
    intro σ τ hσ hτ
    have hq : pt (σ * (s / 2)) (τ * (s / 2)) ∉ Cross s := by
      intro hmem'
      simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        (simp only [one_mul, neg_one_mul, abs_neg, abs_of_pos hspos2] at hmem'
         rcases hmem'.2.2 with h | h <;> linarith)
    have h1 := hout _ hq
    have h2 : dist c (pt (σ * (s / 2)) (τ * (s / 2))) ^ 2
        = (c 0 - σ * (s / 2)) ^ 2 + (c 1 - τ * (s / 2)) ^ 2 := by
      rw [dist_sq_eq]
      simp
    nlinarith [h1, h2, dist_nonneg' c (pt (σ * (s / 2)) (τ * (s / 2)))]
  -- (a) the centre is inside the middle square: the nearest inner corner is that far
  have hboth : |c 0| < s / 2 → |c 1| < s / 2 → Real.sqrt 2 ≤ s := by
    intro h0 h1
    rcases le_total 0 (c 0) with hc0 | hc0
    · rcases le_total 0 (c 1) with hc1 | hc1
      · have h := hcorner 1 1 (Or.inl rfl) (Or.inl rfl)
        simp only [one_mul] at h
        have e0 := sq_shift_le h0 hc0
        have e1 := sq_shift_le h1 hc1
        exact sqrt_two_le_of_sq hspos (by nlinarith [h, e0, e1])
      · have h := hcorner 1 (-1) (Or.inl rfl) (Or.inr rfl)
        simp only [one_mul, neg_one_mul] at h
        have e0 := sq_shift_le h0 hc0
        have e1 := sq_shift_le_neg h1 hc1
        exact sqrt_two_le_of_sq hspos (by nlinarith [h, e0, e1])
    · rcases le_total 0 (c 1) with hc1 | hc1
      · have h := hcorner (-1) 1 (Or.inr rfl) (Or.inl rfl)
        simp only [one_mul, neg_one_mul] at h
        have e0 := sq_shift_le_neg h0 hc0
        have e1 := sq_shift_le h1 hc1
        exact sqrt_two_le_of_sq hspos (by nlinarith [h, e0, e1])
      · have h := hcorner (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        simp only [neg_one_mul] at h
        have e0 := sq_shift_le_neg h0 hc0
        have e1 := sq_shift_le_neg h1 hc1
        exact sqrt_two_le_of_sq hspos (by nlinarith [h, e0, e1])
  -- (b) the centre is in the arm beside the y axis: the two walls at `x = ±s/2` catch it
  have harmy : s / 2 ≤ |c 1| → |c 0| < s / 2 → Real.sqrt 2 ≤ s := by
    intro hbig hsmall
    have hside : ∀ e : ℝ, (e = 1 ∨ e = -1) → 1 ≤ (c 0 - e * (s / 2)) ^ 2 := by
      intro e he
      have hq : pt (e * (s / 2)) (c 1) ∉ Cross s := by
        intro hmem'
        simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
        rcases he with rfl | rfl <;>
          (simp only [one_mul, neg_one_mul, abs_neg, abs_of_pos hspos2] at hmem'
           rcases hmem'.2.2 with h | h <;> linarith)
      have h1 := hout _ hq
      have h2 : dist c (pt (e * (s / 2)) (c 1)) ^ 2 = (c 0 - e * (s / 2)) ^ 2 := by
        rw [dist_sq_eq]
        simp
      nlinarith [h1, h2, dist_nonneg' c (pt (e * (s / 2)) (c 1))]
    have hA := hside 1 (Or.inl rfl)
    have hB := hside (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hA hB
    have ha0 : c 0 ^ 2 < (s / 2) ^ 2 := sq_lt_sq_of_abs_lt hspos2 hsmall
    exact sqrt_two_le_of_sq hspos (by nlinarith [hA, hB, ha0])
  -- (c) the centre is in the arm beside the x axis
  have harmx : s / 2 ≤ |c 0| → |c 1| < s / 2 → Real.sqrt 2 ≤ s := by
    intro hbig hsmall
    have hside : ∀ e : ℝ, (e = 1 ∨ e = -1) → 1 ≤ (c 1 - e * (s / 2)) ^ 2 := by
      intro e he
      have hq : pt (c 0) (e * (s / 2)) ∉ Cross s := by
        intro hmem'
        simp only [Cross, Set.mem_ofPred_eq, pt_zero, pt_one] at hmem'
        rcases he with rfl | rfl <;>
          (simp only [one_mul, neg_one_mul, abs_neg, abs_of_pos hspos2] at hmem'
           rcases hmem'.2.2 with h | h <;> linarith)
      have h1 := hout _ hq
      have h2 : dist c (pt (c 0) (e * (s / 2))) ^ 2 = (c 1 - e * (s / 2)) ^ 2 := by
        rw [dist_sq_eq]
        simp
      nlinarith [h1, h2, dist_nonneg' c (pt (c 0) (e * (s / 2)))]
    have hA := hside 1 (Or.inl rfl)
    have hB := hside (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hA hB
    have ha1 : c 1 ^ 2 < (s / 2) ^ 2 := sq_lt_sq_of_abs_lt hspos2 hsmall
    exact sqrt_two_le_of_sq hspos (by nlinarith [hA, hB, ha1])
  rcases harm with h0 | h1
  · rcases lt_or_ge (|c 1|) (s / 2) with h1 | h1
    · exact hboth h0 h1
    · exact harmy h1 h0
  · rcases lt_or_ge (|c 0|) (s / 2) with h0 | h0
    · exact hboth h0 h1
    · exact harmx h0 h1

theorem cirincross_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (Circle 1) (Cross s))} √2 := by
  constructor
  · refine ⟨{ embeddings := fun _ => IsometryEquiv.refl ℝ²
              disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
              inside := fun _ => ?_ }⟩
    rintro q ⟨p, hp, rfl⟩
    exact circle_subset_cross (le_refl _) hp
  · intro s hs
    obtain ⟨P⟩ := hs
    exact cross_lower P

end SquarePacking
