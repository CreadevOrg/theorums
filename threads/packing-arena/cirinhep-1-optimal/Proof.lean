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


/-! ### The regular heptagon -/

lemma cos_pi_seven_pos : 0 < Real.cos (Real.pi / 7) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma sin_pi_seven_pos : 0 < Real.sin (Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma tan_pi_seven_pos : 0 < Real.tan (Real.pi / 7) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos sin_pi_seven_pos cos_pi_seven_pos

/-- `cos (π/7)` satisfies `8 c ^ 3 - 4 c ^ 2 - 4 c + 1 = 0`, since `cos (3 π/7) = -cos (4 π/7)`. -/
lemma cos_seven_poly :
    8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2
      - 4 * Real.cos (Real.pi / 7) + 1 = 0 := by
  set c := Real.cos (Real.pi / 7) with hc
  have h2 : Real.cos (2 * (Real.pi / 7)) = 2 * c ^ 2 - 1 := by rw [Real.cos_two_mul, hc]
  have h3 : Real.cos (3 * (Real.pi / 7)) = 4 * c ^ 3 - 3 * c := by rw [Real.cos_three_mul, hc]
  have h4 : Real.cos (4 * (Real.pi / 7)) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have h44 : Real.cos (4 * (Real.pi / 7)) = 2 * Real.cos (2 * (Real.pi / 7)) ^ 2 - 1 := by
      rw [show (4:ℝ) * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul]
    rw [h44, h2]
    ring
  have hcos : Real.cos (3 * (Real.pi / 7)) = -Real.cos (4 * (Real.pi / 7)) := by
    rw [show 3 * (Real.pi / 7) = Real.pi - 4 * (Real.pi / 7) by ring, Real.cos_pi_sub]
  rw [h3, h4] at hcos
  have key : 8 * c ^ 4 + 4 * c ^ 3 - 8 * c ^ 2 - 3 * c + 1 = 0 := by linarith
  have hfac : 8 * c ^ 4 + 4 * c ^ 3 - 8 * c ^ 2 - 3 * c + 1
      = (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) := by ring
  rw [hfac] at key
  rcases mul_eq_zero.mp key with h | h
  · have hpos : 0 < c := by rw [hc]; exact cos_pi_seven_pos
    linarith
  · exact h

/-- The arena's closed form `8 s + 8 s c - 16 s c ^ 2` for the side of the heptagon is `2 tan (π/7)`. -/
lemma hep_value :
    8 * Real.sin (Real.pi / 7) + 8 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)
      - 16 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) * Real.cos (Real.pi / 7)
      = 2 * Real.tan (Real.pi / 7) := by
  set c := Real.cos (Real.pi / 7) with hc
  set sn := Real.sin (Real.pi / 7) with hsn
  have hcpos : 0 < c := by rw [hc]; exact cos_pi_seven_pos
  have hpoly : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 := by
    rw [hc]
    exact cos_seven_poly
  rw [Real.tan_eq_sin_div_cos, ← hc, ← hsn]
  rw [show 2 * (sn / c) = 2 * sn / c by ring, eq_div_iff (ne_of_gt hcpos)]
  have key : (8 * sn + 8 * sn * c - 16 * sn * c * c) * c - 2 * sn
      = -(2 * sn) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) := by ring
  have hzero : (8 * sn + 8 * sn * c - 16 * sn * c * c) * c - 2 * sn = 0 := by
    rw [key, hpoly]
    ring
  linarith

/-- A centre one inside every side of a regular `k`-gon: the inward half of the erosion by the
unit disk. -/
lemma polygon_erode {k : ℕ} {s : ℝ} {c : ℝ²}
    (h : ∀ v : ℝ², ‖v‖ < 1 → c + v ∈ RegularPolygon k s) (i : Fin k) :
    c 0 * Real.cos (2 * Real.pi * i / k) + c 1 * Real.sin (2 * Real.pi * i / k) + 1
      ≤ s / (2 * Real.tan (Real.pi / k)) := by
  set cs := Real.cos (2 * Real.pi * i / k) with hcs
  set sn := Real.sin (2 * Real.pi * i / k) with hsn
  have hunit : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      c 0 * cs + c 1 * sn + t ≤ s / (2 * Real.tan (Real.pi / k)) := by
    intro t ht0 ht1
    have hnorm : ‖pt (t * cs) (t * sn)‖ < 1 := by
      have hsq : ‖pt (t * cs) (t * sn)‖ ^ 2 = t ^ 2 := by
        rw [norm_sq_eq_coords]
        simp only [pt_zero, pt_one]
        nlinarith [hunit]
      have hnn : (0:ℝ) ≤ ‖pt (t * cs) (t * sn)‖ := norm_nonneg _
      have hval : ‖pt (t * cs) (t * sn)‖ = t := by
        rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq ht0]
      rw [hval]
      exact ht1
    have hh := h _ hnorm i
    simp only [PiLp.add_apply, pt_zero, pt_one] at hh
    rw [← hcs, ← hsn] at hh
    have hexp : (c 0 + t * cs) * cs + (c 1 + t * sn) * sn
        = (c 0 * cs + c 1 * sn) + t * (cs ^ 2 + sn ^ 2) := by ring
    rw [hexp, hunit, mul_one] at hh
    linarith
  have key2 : ∀ eps : ℝ, 0 < eps →
      c 0 * cs + c 1 * sn + 1 ≤ s / (2 * Real.tan (Real.pi / k)) + eps := by
    intro eps heps
    set d : ℝ := min (eps / 2) 1 with hd
    have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdeps : d ≤ eps / 2 := by rw [hd]; exact min_le_left _ _
    have hh := key (1 - d) (by linarith) (by linarith)
    linarith
  exact le_of_forall_pos_le_add key2

/-- `∑_{i<7} cos (2 π i / 7) = 0`, by telescoping with `2 sin (π/7)`. -/
lemma sum_cos_seven : (∑ i : Fin 7, Real.cos (2 * Real.pi * (i:ℝ) / 7)) = 0 := by
  have htele : (∑ i : Fin 7,
      2 * Real.sin (Real.pi / 7) * Real.cos (2 * Real.pi * (i:ℝ) / 7)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => 2 * Real.sin (Real.pi / 7) * Real.cos (2 * Real.pi * (i:ℝ) / 7)) 7]
    have hterm : ∀ i : ℕ, 2 * Real.sin (Real.pi / 7) * Real.cos (2 * Real.pi * (i:ℝ) / 7)
        = Real.sin ((2 * ((i + 1 : ℕ):ℝ) - 1) * Real.pi / 7)
          - Real.sin ((2 * (i:ℝ) - 1) * Real.pi / 7) := by
      intro i
      rw [show (2 * ((i + 1 : ℕ):ℝ) - 1) * Real.pi / 7
          = 2 * Real.pi * (i:ℝ) / 7 + Real.pi / 7 by push_cast; ring]
      rw [show (2 * (i:ℝ) - 1) * Real.pi / 7 = 2 * Real.pi * (i:ℝ) / 7 - Real.pi / 7 by ring]
      rw [Real.sin_add, Real.sin_sub]
      ring
    simp only [hterm]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin ((2 * (j:ℝ) - 1) * Real.pi / 7)) 7]
    norm_num
    rw [show (13:ℝ) * Real.pi / 7 = 2 * Real.pi - Real.pi / 7 by ring]
    rw [Real.sin_two_pi_sub, show -Real.pi / 7 = -(Real.pi / 7) by ring, Real.sin_neg]
    ring
  rw [← Finset.mul_sum] at htele
  have hne : (2 * Real.sin (Real.pi / 7)) ≠ 0 := by
    have := sin_pi_seven_pos
    linarith
  exact (mul_eq_zero.mp htele).resolve_left hne

/-- `∑_{i<7} sin (2 π i / 7) = 0`, by telescoping with `2 sin (π/7)`. -/
lemma sum_sin_seven : (∑ i : Fin 7, Real.sin (2 * Real.pi * (i:ℝ) / 7)) = 0 := by
  have htele : (∑ i : Fin 7,
      2 * Real.sin (Real.pi / 7) * Real.sin (2 * Real.pi * (i:ℝ) / 7)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => 2 * Real.sin (Real.pi / 7) * Real.sin (2 * Real.pi * (i:ℝ) / 7)) 7]
    have hterm : ∀ i : ℕ, 2 * Real.sin (Real.pi / 7) * Real.sin (2 * Real.pi * (i:ℝ) / 7)
        = (fun j : ℕ => -Real.cos ((2 * (j:ℝ) - 1) * Real.pi / 7)) (i + 1)
          - (fun j : ℕ => -Real.cos ((2 * (j:ℝ) - 1) * Real.pi / 7)) i := by
      intro i
      simp only
      rw [show (2 * ((i + 1 : ℕ):ℝ) - 1) * Real.pi / 7
          = 2 * Real.pi * (i:ℝ) / 7 + Real.pi / 7 by push_cast; ring]
      rw [show (2 * (i:ℝ) - 1) * Real.pi / 7 = 2 * Real.pi * (i:ℝ) / 7 - Real.pi / 7 by ring]
      rw [Real.cos_add, Real.cos_sub]
      ring
    simp only [hterm]
    rw [Finset.sum_range_sub (fun j : ℕ => -Real.cos ((2 * (j:ℝ) - 1) * Real.pi / 7)) 7]
    norm_num
    rw [show (13:ℝ) * Real.pi / 7 = 2 * Real.pi - Real.pi / 7 by ring]
    rw [Real.cos_two_pi_sub, show -Real.pi / 7 = -(Real.pi / 7) by ring, Real.cos_neg]
    ring
  rw [← Finset.mul_sum] at htele
  have hne : (2 * Real.sin (Real.pi / 7)) ≠ 0 := by
    have := sin_pi_seven_pos
    linarith
  exact (mul_eq_zero.mp htele).resolve_left hne

/-- A unit vector dotted with a point of the open unit disk is less than one. -/
lemma dot_lt_one {p : ℝ²} {cs sn : ℝ} (hunit : cs ^ 2 + sn ^ 2 = 1)
    (hp : p 0 ^ 2 + p 1 ^ 2 < 1) : p 0 * cs + p 1 * sn < 1 := by
  have hsq : (p 0 * cs + p 1 * sn) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    nlinarith [hunit, sq_nonneg (p 0 * sn - p 1 * cs)]
  have hlt := abs_lt_one_of_sq_lt_one (a := p 0 * cs + p 1 * sn) (by nlinarith [hsq, hp])
  linarith [(abs_lt.mp hlt).2]

/-- The unit circle fits in the regular heptagon of side `2 tan (π/7)`. -/
lemma circle_subset_hep {s : ℝ} (hs : 2 * Real.tan (Real.pi / 7) ≤ s) :
    Circle 1 ⊆ RegularPolygon 7 s := by
  intro p hp
  simp only [Circle, Set.mem_ofPred_eq] at hp
  have hone : ((1:ℝ≥0):ℝ) ^ 2 = 1 := by norm_num
  have hp' : p 0 ^ 2 + p 1 ^ 2 < 1 := by linarith
  have hden : 0 < 2 * Real.tan (Real.pi / 7) := by
    have := tan_pi_seven_pos
    linarith
  have hge : (1:ℝ) ≤ s / (2 * Real.tan (Real.pi / 7)) := by
    rw [le_div_iff₀ hden]
    linarith
  simp only [RegularPolygon, Set.mem_ofPred_eq]
  intro i
  have hdot := dot_lt_one (p := p)
    (cs := Real.cos (2 * Real.pi * (i:ℝ) / 7)) (sn := Real.sin (2 * Real.pi * (i:ℝ) / 7))
    (Real.cos_sq_add_sin_sq _) hp'
  linarith

/-- One unit circle in a regular heptagon of side `s` needs `s ≥ 2 tan (π/7)`. -/
lemma hep_lower {s : ℝ} (h : Nonempty (Packing 1 (Circle 1) (RegularPolygon 7 s))) :
    2 * Real.tan (Real.pi / 7) ≤ s := by
  obtain ⟨P⟩ := h
  set c : ℝ² := P.embeddings 0 0 with hc
  have hball : ∀ v : ℝ², ‖v‖ < 1 → c + v ∈ RegularPolygon 7 s := by
    intro v hv
    have hh := mem_of_disk P 0 hv
    simpa [hc] using hh
  have hside : ∀ i : Fin 7,
      c 0 * Real.cos (2 * Real.pi * (i:ℝ) / 7) + c 1 * Real.sin (2 * Real.pi * (i:ℝ) / 7)
        ≤ s / (2 * Real.tan (Real.pi / 7)) - 1 := by
    intro i
    have hh := polygon_erode hball i
    linarith
  have hsum : (∑ i : Fin 7, (c 0 * Real.cos (2 * Real.pi * (i:ℝ) / 7)
      + c 1 * Real.sin (2 * Real.pi * (i:ℝ) / 7)))
      ≤ 7 * (s / (2 * Real.tan (Real.pi / 7)) - 1) := by
    calc (∑ i : Fin 7, (c 0 * Real.cos (2 * Real.pi * (i:ℝ) / 7)
          + c 1 * Real.sin (2 * Real.pi * (i:ℝ) / 7)))
        ≤ ∑ _i : Fin 7, (s / (2 * Real.tan (Real.pi / 7)) - 1) :=
          Finset.sum_le_sum (fun i _ => hside i)
      _ = 7 * (s / (2 * Real.tan (Real.pi / 7)) - 1) := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  have hzero : (∑ i : Fin 7, (c 0 * Real.cos (2 * Real.pi * (i:ℝ) / 7)
      + c 1 * Real.sin (2 * Real.pi * (i:ℝ) / 7))) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cos_seven, sum_sin_seven]
    ring
  rw [hzero] at hsum
  have hr : (1:ℝ) ≤ s / (2 * Real.tan (Real.pi / 7)) := by linarith
  have hden : 0 < 2 * Real.tan (Real.pi / 7) := by
    have := tan_pi_seven_pos
    linarith
  rw [le_div_iff₀ hden] at hr
  linarith

theorem cirinhep_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (Circle 1) (RegularPolygon 7 s))} (8 * (Real.sin (Real.pi / 7)) + 8 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) - 16 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) := by
  have hV := hep_value
  constructor
  · rw [hV]
    refine ⟨{ embeddings := fun _ => IsometryEquiv.refl ℝ²
              disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
              inside := fun _ => ?_ }⟩
    rintro q ⟨p, hp, rfl⟩
    exact circle_subset_hep le_rfl hp
  · intro s hs
    rw [hV]
    exact hep_lower hs

end SquarePacking
