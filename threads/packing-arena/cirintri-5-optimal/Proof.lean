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

@[expose] public section

open scoped NNReal
open Set Metric

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/-! ### Generic lemmas -/



lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, sq]

lemma dist_sq_eq (q c : ℝ²) : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, sq]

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

/-! ### The equilateral triangle -/

/-- The inradius of the equilateral triangle of side `s`. -/
noncomputable def tR (s : ℝ) : ℝ := s / (2 * Real.sqrt 3)

/-- The inward unit normals of the three sides. -/
noncomputable def ux : Fin 3 → ℝ := ![1, -(1 / 2), -(1 / 2)]
noncomputable def uy : Fin 3 → ℝ := ![0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)]

/-- The distance from `p` to side `i`: positive inside the triangle. -/
noncomputable def E (s : ℝ) (i : Fin 3) (p : ℝ²) : ℝ := tR s - (p 0 * ux i + p 1 * uy i)

/-- The distance from `p` to side `i` of the triangle eroded by one. -/
noncomputable def D (s : ℝ) (i : Fin 3) (p : ℝ²) : ℝ := E s i p - 1

lemma u_norm (i : Fin 3) : ux i ^ 2 + uy i ^ 2 = 1 := by
  fin_cases i <;> simp [ux, uy] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma u_sum : (∑ i : Fin 3, ux i) = 0 ∧ (∑ i : Fin 3, uy i) = 0 := by
  constructor <;> simp [ux, uy, Fin.sum_univ_three] <;> norm_num

@[simp] lemma E_zero (s : ℝ) (p : ℝ²) : E s 0 p = tR s - p 0 := by
  simp [E, ux, uy]

@[simp] lemma E_one (s : ℝ) (p : ℝ²) :
    E s 1 p = tR s + p 0 / 2 - Real.sqrt 3 * p 1 / 2 := by
  simp [E, ux, uy]; ring

@[simp] lemma E_two (s : ℝ) (p : ℝ²) :
    E s 2 p = tR s + p 0 / 2 + Real.sqrt 3 * p 1 / 2 := by
  simp [E, ux, uy]; ring

lemma E_add (s : ℝ) (i : Fin 3) (p v : ℝ²) :
    E s i (p + v) = E s i p - (v 0 * ux i + v 1 * uy i) := by
  simp only [E, PiLp.add_apply]; ring

lemma E_addRight (s : ℝ) (i : Fin 3) (v p : ℝ²) :
    E s i ((IsometryEquiv.addRight v) p) = E s i v - (p 0 * ux i + p 1 * uy i) := by
  simp only [E, IsometryEquiv.addRight_apply, PiLp.add_apply]; ring

lemma E_sum (s : ℝ) (p : ℝ²) : E s 0 p + E s 1 p + E s 2 p = 3 * tR s := by
  simp only [E_zero, E_one, E_two]; ring

lemma D_sum {s : ℝ} {p : ℝ²} : D s 0 p + D s 1 p + D s 2 p = 3 * (tR s - 1) := by
  have h := E_sum s p
  simp only [D]; linarith

/-- The three linear functionals agree with the trigonometric definition. -/
lemma trig_eq (p : ℝ²) (k : Fin 3) :
    p 0 * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
      + p 1 * Real.sin (2 * Real.pi * ((k : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = p 0 * ux k + p 1 * uy k := by
  have hc1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  fin_cases k
  · show p 0 * Real.cos (2 * Real.pi * (((0 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        + p 1 * Real.sin (2 * Real.pi * (((0 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        = p 0 * ux 0 + p 1 * uy 0
    simp [ux, uy]
  · have harg : (2 * Real.pi * (((1 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 * Real.pi / 3 := by
      norm_num
    show p 0 * Real.cos (2 * Real.pi * (((1 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        + p 1 * Real.sin (2 * Real.pi * (((1 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        = p 0 * ux 1 + p 1 * uy 1
    rw [harg, hc1, hs1]
    simp only [ux, uy]
    norm_num
  · have harg : (2 * Real.pi * (((2 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 4 * Real.pi / 3 := by
      norm_num
      ring
    show p 0 * Real.cos (2 * Real.pi * (((2 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        + p 1 * Real.sin (2 * Real.pi * (((2 : Fin 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
        = p 0 * ux 2 + p 1 * uy 2
    rw [harg, hc2, hs2]
    simp only [ux, uy]
    norm_num

lemma hR_eq (s : ℝ) : s / (2 * Real.tan (Real.pi / ((3 : ℕ) : ℝ))) = tR s := by
  have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3c, Real.tan_pi_div_three]
  simp only [tR]

/-- A point of the triangle is behind all three sides. -/
lemma E_pos_of_mem {s : ℝ} {p : ℝ²} (h : p ∈ RegularPolygon 3 s) (k : Fin 3) : 0 < E s k p := by
  have hk := h k
  rw [trig_eq p k, hR_eq] at hk
  simp only [E]
  linarith

/-- A point behind all three sides lies in the triangle. -/
lemma mem_of_E {s : ℝ} {p : ℝ²} (h : ∀ k : Fin 3, 0 < E s k p) : p ∈ RegularPolygon 3 s := by
  intro k
  rw [trig_eq p k, hR_eq]
  have hk := h k
  simp only [E] at hk
  linarith

/-- The unit disc of radius one, translated by `v`, sits in the triangle when `v` is one
away from every side. -/
lemma shift_subset_triangle {s : ℝ} {v : ℝ²} (h : ∀ i : Fin 3, 1 ≤ E s i v) :
    (IsometryEquiv.addRight v) '' Circle 1 ⊆ RegularPolygon 3 s := by
  rintro q ⟨p, hp, rfl⟩
  have hpn : ‖p‖ < 1 := by
    have h' := hp
    simp only [Circle, Set.mem_setOf_eq, one_pow] at h'
    nlinarith [norm_sq_eq_coords p, norm_nonneg p,
      (by norm_num : ((1 : ℝ≥0) : ℝ) ^ 2 = 1)]
  have hdot : ∀ i : Fin 3, |p 0 * ux i + p 1 * uy i| ≤ ‖p‖ := by
    intro i
    have hu := u_norm i
    have hLag : (p 0 * ux i + p 1 * uy i) ^ 2 + (p 0 * uy i - p 1 * ux i) ^ 2
        = (p 0 ^ 2 + p 1 ^ 2) * (ux i ^ 2 + uy i ^ 2) := by ring
    have hsq : (p 0 * ux i + p 1 * uy i) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_eq_coords]
      nlinarith [sq_nonneg (p 0 * uy i - p 1 * ux i)]
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg p]
  have key : ∀ i : Fin 3, 0 < E s i ((IsometryEquiv.addRight v) p) := by
    intro i
    have hE := E_addRight s i v p
    have hb := hdot i
    have hv := h i
    rw [abs_le] at hb
    rw [hE]
    linarith [hb.2]
  exact mem_of_E key

/-! ### Erosion: centres are one away from every side -/

noncomputable def uvec (i : Fin 3) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (ux i) + EuclideanSpace.single (1 : Fin 2) (uy i)

lemma uvec_zero (i : Fin 3) : uvec i 0 = ux i := by simp [uvec, PiLp.add_apply]
lemma uvec_one (i : Fin 3) : uvec i 1 = uy i := by simp [uvec, PiLp.add_apply]

lemma norm_uvec (i : Fin 3) : ‖uvec i‖ = 1 := by
  have h := u_norm i
  have hsq : ‖uvec i‖ ^ 2 = ux i ^ 2 + uy i ^ 2 := by
    rw [norm_sq_eq_coords, uvec_zero, uvec_one]
  nlinarith [norm_nonneg (uvec i)]

lemma E_uvec (s : ℝ) (k : Fin 3) (c : ℝ²) (t : ℝ) :
    E s k (c + t • uvec k) = E s k c - t := by
  have h := u_norm k
  have h2 : ux k * ux k + uy k * uy k = (1 : ℝ) := by nlinarith [h]
  have h3 : t * (ux k * ux k) + t * (uy k * uy k) = t := by
    rw [← mul_add, h2, mul_one]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uvec_zero, uvec_one, E]
  linarith [h3]

/-- A centre of a packed unit circle is at distance at least one from each side. -/
lemma centre_one_away {n : ℕ} {s : ℝ} (P : Packing n (Circle 1) (RegularPolygon 3 s))
    (i : Fin n) (k : Fin 3) : 1 ≤ E s k (P.embeddings i 0) := by
  by_cases h : 1 ≤ E s k (P.embeddings i 0)
  · exact h
  · exfalso
    push Not at h
    set c : ℝ² := P.embeddings i 0 with hc
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, max (E s k c) 0 < t ∧ t < 1 := by
      have hmax : max (E s k c) 0 < 1 := max_lt h (by norm_num)
      refine ⟨(max (E s k c) 0 + 1) / 2, ?_, ?_⟩ <;> linarith
    have htpos : 0 < t := lt_of_le_of_lt (le_max_right (E s k c) 0) ht1
    have hdisk : c + t • uvec k ∈ P.embeddings i '' Circle 1 := by
      rw [image_circle_one]
      show dist (c + t • uvec k) c < 1
      rw [dist_eq_norm, show c + t • uvec k - c = t • uvec k by abel]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, norm_uvec, mul_one]
      exact ht2
    have hin := P.inside i hdisk
    have hpos := E_pos_of_mem hin k
    have hval := E_uvec s k c t
    linarith [le_max_left (E s k c) 0]

/-! ### The pigeonhole bound -/

/-- The quadratic bound behind the pigeonhole: on the hexagon `|a|, |b|, |a+b| ≤ 3M/2` the
form `a² + ab + b²` is at most `9M²/4`. -/
lemma core (a b M : ℝ) (hM : 0 ≤ M) (ha : |a| ≤ 3 * M / 2) (hb : |b| ≤ 3 * M / 2)
    (hab2 : |a + b| ≤ 3 * M / 2) : a ^ 2 + a * b + b ^ 2 ≤ 9 * M ^ 2 / 4 := by
  rcases abs_le.mp ha with ⟨ha1, ha2⟩
  rcases abs_le.mp hb with ⟨hb1, hb2⟩
  rcases abs_le.mp hab2 with ⟨hu1, hu2⟩
  by_cases hsign : 0 ≤ a * b
  · nlinarith [sq_nonneg (a + b), sq_nonneg M, hM]
  · push Not at hsign
    have hkey : a ^ 2 + a * b + b ^ 2 = |a| ^ 2 - |a| * |b| + |b| ^ 2 := by
      rw [sq_abs, sq_abs]
      by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
      · exfalso; nlinarith
      · rw [abs_of_nonneg ha0, abs_of_neg (by linarith)]; ring
      · rw [abs_of_neg (by linarith), abs_of_nonneg hb0]; ring
      · exfalso; nlinarith
    rw [hkey]
    have hA : |a| ≤ 3 * M / 2 := abs_le.mpr ⟨ha1, ha2⟩
    have hB : |b| ≤ 3 * M / 2 := abs_le.mpr ⟨hb1, hb2⟩
    by_cases hBA : |b| ≤ |a|
    · nlinarith [abs_nonneg a, abs_nonneg b]
    · push Not at hBA
      nlinarith [abs_nonneg a, abs_nonneg b]

/-- Two points of the inner triangle whose side distances agree to `3M/2` are `√3 M` apart. -/
lemma bucket_dist {s M : ℝ} (hM : M = tR s - 1) (hMnn : 0 ≤ M) {p q : ℝ²}
    (h0 : |D s 0 p - D s 0 q| ≤ 3 * M / 2)
    (h1 : |D s 1 p - D s 1 q| ≤ 3 * M / 2)
    (h2 : |D s 2 p - D s 2 q| ≤ 3 * M / 2) :
    dist p q ^ 2 ≤ 3 * M ^ 2 := by
  have hshe : |D s 1 p - D s 1 q + (D s 2 p - D s 2 q)| ≤ 3 * M / 2 := by
    have hsum : (D s 0 p - D s 0 q) + (D s 1 p - D s 1 q) + (D s 2 p - D s 2 q) = 0 := by
      have hp := D_sum (s := s) (p := p)
      have hq := D_sum (s := s) (p := q)
      linarith
    rw [abs_le] at h0 ⊢
    constructor <;> linarith [h0.1, h0.2]
  have hid : dist p q ^ 2 = (D s 1 p - D s 1 q + (D s 2 p - D s 2 q)) ^ 2
      + (D s 2 p - D s 2 q - (D s 1 p - D s 1 q)) ^ 2 / 3 := by
    simp only [D, E_zero, E_one, E_two, dist_sq_eq]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hcore := core (D s 1 p - D s 1 q) (D s 2 p - D s 2 q) M hMnn h1 h2 hshe
  rw [hid]
  nlinarith [hcore]

/-- Which of the four pieces of the inner triangle a point falls in. -/
noncomputable def bucket (s : ℝ) (p : ℝ²) : Fin 4 :=
  if 3 * (tR s - 1) ≤ 2 * D s 0 p then 0
  else if 3 * (tR s - 1) ≤ 2 * D s 1 p then 1
  else if 3 * (tR s - 1) ≤ 2 * D s 2 p then 2 else 3

/-- The four pieces, with the side distances that characterise them. -/
lemma bucket_cases (s : ℝ) (p : ℝ²) :
    (3 * (tR s - 1) ≤ 2 * D s 0 p ∧ bucket s p = 0) ∨
    (2 * D s 0 p < 3 * (tR s - 1) ∧ 3 * (tR s - 1) ≤ 2 * D s 1 p ∧ bucket s p = 1) ∨
    (2 * D s 0 p < 3 * (tR s - 1) ∧ 2 * D s 1 p < 3 * (tR s - 1) ∧
      3 * (tR s - 1) ≤ 2 * D s 2 p ∧ bucket s p = 2) ∨
    (2 * D s 0 p < 3 * (tR s - 1) ∧ 2 * D s 1 p < 3 * (tR s - 1) ∧
      2 * D s 2 p < 3 * (tR s - 1) ∧ bucket s p = 3) := by
  by_cases h0 : 3 * (tR s - 1) ≤ 2 * D s 0 p
  · exact Or.inl ⟨h0, by rw [bucket, if_pos h0]⟩
  · by_cases h1 : 3 * (tR s - 1) ≤ 2 * D s 1 p
    · refine Or.inr (Or.inl ⟨not_le.mp h0, h1, ?_⟩)
      rw [bucket, if_neg h0, if_pos h1]
    · by_cases h2 : 3 * (tR s - 1) ≤ 2 * D s 2 p
      · refine Or.inr (Or.inr (Or.inl ⟨not_le.mp h0, not_le.mp h1, h2, ?_⟩))
        rw [bucket, if_neg h0, if_neg h1, if_pos h2]
      · refine Or.inr (Or.inr (Or.inr ⟨not_le.mp h0, not_le.mp h1, not_le.mp h2, ?_⟩))
        rw [bucket, if_neg h0, if_neg h1, if_neg h2]

/-- Points of the inner triangle in the same piece have side distances within `3M/2`. -/
lemma bucket_delta {s : ℝ} {p q : ℝ²}
    (hsp : D s 0 p + D s 1 p + D s 2 p = 3 * (tR s - 1))
    (hsq : D s 0 q + D s 1 q + D s 2 q = 3 * (tR s - 1))
    (hp : ∀ k : Fin 3, 0 ≤ D s k p) (hq : ∀ k : Fin 3, 0 ≤ D s k q)
    (hb : bucket s p = bucket s q) (k : Fin 3) :
    |D s k p - D s k q| ≤ 3 * (tR s - 1) / 2 := by
  set M := tR s - 1 with hM
  have hsp' : D s 0 p + D s 1 p + D s 2 p = 3 * M := by rw [hM]; exact hsp
  have hsq' : D s 0 q + D s 1 q + D s 2 q = 3 * M := by rw [hM]; exact hsq
  rcases bucket_cases s p with ⟨a0, hbp0⟩ | ⟨a0, a1, hbp1⟩ | ⟨a0, a1, a2, hbp2⟩ | ⟨a0, a1, a2, hbp3⟩
  · have hbq : bucket s q = 0 := by rw [← hb, hbp0]
    rcases bucket_cases s q with ⟨b0, hq0⟩ | ⟨b0, b1, hq1⟩ | ⟨b0, b1, b2, hq2⟩ | ⟨b0, b1, b2, hq3⟩
    · -- both in the piece at side 0
      have hp1 : D s 1 p ≤ 3 * M / 2 := by linarith [hp 1, hp 2, hsp', a0]
      have hp2 : D s 2 p ≤ 3 * M / 2 := by linarith [hp 1, hp 2, hsp', a0]
      have hq1' : D s 1 q ≤ 3 * M / 2 := by linarith [hq 1, hq 2, hsq', b0]
      have hq2' : D s 2 q ≤ 3 * M / 2 := by linarith [hq 1, hq 2, hsq', b0]
      have hpbig : D s 0 p ≤ 3 * M := by linarith [hp 1, hp 2, hsp']
      have hqbig : D s 0 q ≤ 3 * M := by linarith [hq 1, hq 2, hsq']
      have hpal : 3 * M / 2 ≤ D s 0 p := by linarith [a0]
      have hqal : 3 * M / 2 ≤ D s 0 q := by linarith [b0]
      fin_cases k
      · change |D s 0 p - D s 0 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hpbig, hqbig, hpal, hqal]
      · change |D s 1 p - D s 1 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 1, hq 1, hp1, hq1']
      · change |D s 2 p - D s 2 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 2, hq 2, hp2, hq2']
    · exact absurd (hq1.symm.trans hbq) (by simp)
    · exact absurd (hq2.symm.trans hbq) (by simp)
    · exact absurd (hq3.symm.trans hbq) (by simp)
  · have hbq : bucket s q = 1 := by rw [← hb, hbp1]
    rcases bucket_cases s q with ⟨b0, hq0⟩ | ⟨b0, b1, hq1⟩ | ⟨b0, b1, b2, hq2⟩ | ⟨b0, b1, b2, hq3⟩
    · exact absurd (hq0.symm.trans hbq) (by simp)
    · -- both in the piece at side 1
      have hp0 : D s 0 p ≤ 3 * M / 2 := by linarith [hp 0, hp 2, hsp', a1]
      have hp2 : D s 2 p ≤ 3 * M / 2 := by linarith [hp 0, hp 2, hsp', a1]
      have hq0' : D s 0 q ≤ 3 * M / 2 := by linarith [hq 0, hq 2, hsq', b1]
      have hq2' : D s 2 q ≤ 3 * M / 2 := by linarith [hq 0, hq 2, hsq', b1]
      have hpbig : D s 1 p ≤ 3 * M := by linarith [hp 0, hp 2, hsp']
      have hqbig : D s 1 q ≤ 3 * M := by linarith [hq 0, hq 2, hsq']
      have hpal : 3 * M / 2 ≤ D s 1 p := by linarith [a1]
      have hqal : 3 * M / 2 ≤ D s 1 q := by linarith [b1]
      fin_cases k
      · change |D s 0 p - D s 0 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 0, hq 0, hp0, hq0']
      · change |D s 1 p - D s 1 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hpbig, hqbig, hpal, hqal]
      · change |D s 2 p - D s 2 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 2, hq 2, hp2, hq2']
    · exact absurd (hq2.symm.trans hbq) (by simp)
    · exact absurd (hq3.symm.trans hbq) (by simp)
  · have hbq : bucket s q = 2 := by rw [← hb, hbp2]
    rcases bucket_cases s q with ⟨b0, hq0⟩ | ⟨b0, b1, hq1⟩ | ⟨b0, b1, b2, hq2⟩ | ⟨b0, b1, b2, hq3⟩
    · exact absurd (hq0.symm.trans hbq) (by simp)
    · exact absurd (hq1.symm.trans hbq) (by simp)
    · -- both in the piece at side 2
      have hp0 : D s 0 p ≤ 3 * M / 2 := by linarith [hp 0, hp 1, hsp', a2]
      have hp1 : D s 1 p ≤ 3 * M / 2 := by linarith [hp 0, hp 1, hsp', a2]
      have hq0' : D s 0 q ≤ 3 * M / 2 := by linarith [hq 0, hq 1, hsq', b2]
      have hq1' : D s 1 q ≤ 3 * M / 2 := by linarith [hq 0, hq 1, hsq', b2]
      have hpbig : D s 2 p ≤ 3 * M := by linarith [hp 0, hp 1, hsp']
      have hqbig : D s 2 q ≤ 3 * M := by linarith [hq 0, hq 1, hsq']
      have hpal : 3 * M / 2 ≤ D s 2 p := by linarith [a2]
      have hqal : 3 * M / 2 ≤ D s 2 q := by linarith [b2]
      fin_cases k
      · change |D s 0 p - D s 0 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 0, hq 0, hp0, hq0']
      · change |D s 1 p - D s 1 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 1, hq 1, hp1, hq1']
      · change |D s 2 p - D s 2 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hpbig, hqbig, hpal, hqal]
    · exact absurd (hq3.symm.trans hbq) (by simp)
  · have hbq : bucket s q = 3 := by rw [← hb, hbp3]
    rcases bucket_cases s q with ⟨b0, hq0⟩ | ⟨b0, b1, hq1⟩ | ⟨b0, b1, b2, hq2⟩ | ⟨b0, b1, b2, hq3⟩
    · exact absurd (hq0.symm.trans hbq) (by simp)
    · exact absurd (hq1.symm.trans hbq) (by simp)
    · exact absurd (hq2.symm.trans hbq) (by simp)
    · -- both in the middle piece
      have ha0 : D s 0 p ≤ 3 * M / 2 := by linarith [a0]
      have ha1 : D s 1 p ≤ 3 * M / 2 := by linarith [a1]
      have ha2 : D s 2 p ≤ 3 * M / 2 := by linarith [a2]
      have hb0' : D s 0 q ≤ 3 * M / 2 := by linarith [b0]
      have hb1' : D s 1 q ≤ 3 * M / 2 := by linarith [b1]
      have hb2' : D s 2 q ≤ 3 * M / 2 := by linarith [b2]
      fin_cases k
      · change |D s 0 p - D s 0 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 0, hq 0, ha0, hb0']
      · change |D s 1 p - D s 1 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 1, hq 1, ha1, hb1']
      · change |D s 2 p - D s 2 q| ≤ 3 * M / 2
        rw [abs_le]; constructor <;> linarith [hp 2, hq 2, ha2, hb2']

/-- Five or more unit circles need an equilateral triangle of side at least `4 + 2√3`. -/
theorem cirintri_lower {n : ℕ} (hn : 5 ≤ n) {s : ℝ}
    (h : Nonempty (Packing n (Circle 1) (RegularPolygon 3 s))) : 4 + 2 * Real.sqrt 3 ≤ s := by
  obtain ⟨P⟩ := h
  set M := tR s - 1 with hM
  have hn0 : 0 < n := by omega
  have hD : ∀ i : Fin n, ∀ k : Fin 3, 0 ≤ D s k (P.embeddings i 0) := by
    intro i k
    have := centre_one_away P i k
    simp only [D]; linarith
  have hMnn : 0 ≤ M := by
    have h0 := hD ⟨0, hn0⟩ 0
    have h1 := hD ⟨0, hn0⟩ 1
    have h2 := hD ⟨0, hn0⟩ 2
    have hsum := D_sum (s := s) (p := P.embeddings ⟨0, hn0⟩ 0)
    simp only [D] at h0 h1 h2 hsum
    linarith
  have h3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin n => bucket s (P.embeddings i 0)) (by
      simp only [Fintype.card_fin]
      omega)
  have hΔ : ∀ k : Fin 3, |D s k (P.embeddings i 0) - D s k (P.embeddings j 0)|
      ≤ 3 * M / 2 := by
    intro k
    have hsp := D_sum (s := s) (p := P.embeddings i 0)
    have hsq := D_sum (s := s) (p := P.embeddings j 0)
    exact bucket_delta hsp hsq (hD i) (hD j) hbij k
  have hdist := bucket_dist hM hMnn (hΔ 0) (hΔ 1) (hΔ 2)
  have hsep : 2 ≤ dist (P.embeddings i 0) (P.embeddings j 0) := centres_apart (P.disjoint hij)
  have h4 : (4 : ℝ) ≤ 3 * M ^ 2 := by
    nlinarith [hsep, hdist, dist_nonneg (x := P.embeddings i 0) (y := P.embeddings j 0)]
  -- M ≥ 2/√3
  have hMge : 2 / Real.sqrt 3 ≤ M := by
    rw [div_le_iff₀ h3pos]
    nlinarith [h4, hMnn, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  -- s = 2√3 * tR s = 2√3 * (M + 1)
  have hs : s = 2 * Real.sqrt 3 * (M + 1) := by
    simp only [hM, tR]
    field_simp
    ring
  rw [hs]
  nlinarith [hMge, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- A packing built from a list of centres that are one inside and two apart. -/
lemma packing_of_centres {n : ℕ} {s : ℝ} (c : Fin n → ℝ²)
    (hfar : ∀ i k, 1 ≤ E s k (c i)) (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) :
    Nonempty (Packing n (Circle 1) (RegularPolygon 3 s)) :=
  ⟨{ embeddings := fun i => IsometryEquiv.addRight (c i)
     disjoint := fun i j hij => shift_disjoint (hsep i j hij)
     inside := fun i => shift_subset_triangle (hfar i) }⟩

/-- The point with coordinates `a/√3` and `b`. -/
noncomputable def mk (a b : ℝ) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (a / Real.sqrt 3) + EuclideanSpace.single (1 : Fin 2) b

@[simp] lemma mk_zero (a b : ℝ) : mk a b 0 = a / Real.sqrt 3 := by
  simp [mk, PiLp.add_apply]
@[simp] lemma mk_one (a b : ℝ) : mk a b 1 = b := by simp [mk, PiLp.add_apply]

noncomputable def c5 : Fin 5 → ℝ² :=
  ![mk 2 (-2), mk 2 0, mk 2 2, mk (-1) (-1), mk (-1) 1]

noncomputable def c6 : Fin 6 → ℝ² :=
  ![mk 2 (-2), mk 2 0, mk 2 2, mk (-1) (-1), mk (-1) 1, mk (-4) 0]

theorem cirintri_5_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 5 (Circle 1) (RegularPolygon 3 s))} (4 + 2 * Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR : tR (4 + 2 * Real.sqrt 3) = 1 + 2 / Real.sqrt 3 := by
    simp only [tR]
    field_simp
    nlinarith [h3]
  constructor
  · refine packing_of_centres c5 ?_ ?_
    · intro i k
      fin_cases i <;> fin_cases k <;>
        simp [c5, E_zero, E_one, E_two, hR] <;>
        (field_simp; nlinarith [h3, h3pos])
    · intro i j hij
      have hsq : 4 ≤ dist (c5 i) (c5 j) ^ 2 := by
        rw [dist_sq_eq]
        fin_cases i <;> fin_cases j <;>
          simp [c5, mk_zero, mk_one] <;>
          first
            | (exfalso; exact hij rfl)
            | (field_simp; nlinarith [h3, h3pos])
      nlinarith [hsq, dist_nonneg (x := c5 i) (y := c5 j)]
  · intro s hs
    exact cirintri_lower (by norm_num) hs

theorem cirintri_6_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 6 (Circle 1) (RegularPolygon 3 s))} (4 + 2 * Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR : tR (4 + 2 * Real.sqrt 3) = 1 + 2 / Real.sqrt 3 := by
    simp only [tR]
    field_simp
    nlinarith [h3]
  constructor
  · refine packing_of_centres c6 ?_ ?_
    · intro i k
      fin_cases i <;> fin_cases k <;>
        simp [c6, E_zero, E_one, E_two, hR] <;>
        (field_simp; nlinarith [h3, h3pos])
    · intro i j hij
      have hsq : 4 ≤ dist (c6 i) (c6 j) ^ 2 := by
        rw [dist_sq_eq]
        fin_cases i <;> fin_cases j <;>
          simp [c6, mk_zero, mk_one] <;>
          first
            | (exfalso; exact hij rfl)
            | (field_simp; nlinarith [h3, h3pos])
      nlinarith [hsq, dist_nonneg (x := c6 i) (y := c6 j)]
  · intro s hs
    exact cirintri_lower (by norm_num) hs

end SquarePacking
