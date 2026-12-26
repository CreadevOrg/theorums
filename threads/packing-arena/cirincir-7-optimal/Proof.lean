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


/-- the square of the distance, in the two coordinates -/
lemma dist_sq_eq (q c : ℝ²) :
    dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Real.sq_sqrt (by positivity)]

/-- the square of the norm, in the two coordinates -/
lemma norm_sq_eq_coords (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simpa using dist_sq_eq q 0

/-- a coordinate difference is at most the distance -/
lemma coord_le_dist (q c : ℝ²) (j : Fin 2) : |q j - c j| ≤ dist q c := by
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hds : dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := dist_sq_eq q c
  have key : |q j - c j| ^ 2 ≤ dist q c ^ 2 := by
    rw [hds, sq_abs]
    rcases hj with rfl | rfl
    · nlinarith [sq_nonneg (q 1 - c 1)]
    · nlinarith [sq_nonneg (q 0 - c 0)]
  nlinarith [abs_nonneg (q j - c j), (dist_nonneg : (0:ℝ) ≤ dist q c)]

/-- the dot product, in the two coordinates -/
noncomputable def dot (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

/-- the cross product, in the two coordinates -/
noncomputable def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

/-- the distance through the dot product -/
lemma dist_sq_dot (u v : ℝ²) : dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * dot u v := by
  rw [dist_sq_eq, norm_sq_eq_coords, norm_sq_eq_coords, dot]
  ring

/-- in the plane, the dot product of two vectors is read through any third one -/
lemma dot_mul_norm_sq (w u v : ℝ²) :
    dot u v * ‖w‖ ^ 2 = dot w u * dot w v + cross w u * cross w v := by
  rw [dot, dot, dot, cross, cross, norm_sq_eq_coords]
  ring

/-- four vectors in the plane have a pair whose dot product is not negative -/
lemma exists_dot_nonneg (v : Fin 4 → ℝ²) :
    ∃ i j : Fin 4, i ≠ j ∧ 0 ≤ dot (v i) (v j) := by
  by_contra h
  push Not at h
  have hv0 : v 0 ≠ 0 := by
    intro hzero
    have := h 0 1 (by decide)
    rw [hzero, dot] at this
    norm_num at this
  have hpos : 0 < ‖v 0‖ ^ 2 := by
    have := norm_pos_iff.mpr hv0
    positivity
  have hcross : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      cross (v 0) (v i) * cross (v 0) (v j) < 0 := by
    intro i j hi hj hij
    have hid := dot_mul_norm_sq (v 0) (v i) (v j)
    have hai : dot (v 0) (v i) < 0 := h 0 i (Ne.symm hi)
    have haj : dot (v 0) (v j) < 0 := h 0 j (Ne.symm hj)
    have hdots : dot (v i) (v j) < 0 := h i j hij
    have hprod : 0 < dot (v 0) (v i) * dot (v 0) (v j) :=
      mul_pos_of_neg_of_neg hai haj
    nlinarith [hid, hpos, hprod]
  have c1 := hcross 1 2 (by decide) (by decide) (by decide)
  have c2 := hcross 2 3 (by decide) (by decide) (by decide)
  have c3 := hcross 1 3 (by decide) (by decide) (by decide)
  nlinarith [c1, c2, c3, sq_nonneg (cross (v 0) (v 2))]

/-- a point is in a circle exactly when it is nearer to the centre than the radius -/
lemma mem_circle_iff {R : ℝ≥0} {p : ℝ²} : p ∈ Circle R ↔ ‖p‖ < (R : ℝ) := by
  have hp := norm_sq_eq_coords p
  have hR : (0 : ℝ) ≤ (R : ℝ) := R.coe_nonneg
  have hn : (0 : ℝ) ≤ ‖p‖ := norm_nonneg p
  rw [Circle, mem_ofPred_eq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hsq : (R : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith
    nlinarith
  · intro h
    have hsq : ‖p‖ ^ 2 < (R : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- the image of the open unit disk by an isometry is the open disk about the image of the centre -/
lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_circle_iff] at hp
    rw [mem_ofPred_eq, φ.dist_eq, dist_zero_right]
    exact hp
  · intro hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [mem_circle_iff, ← dist_zero_right (φ.symm q)]
    have h : dist (φ.symm q) (φ.symm (φ 0)) = dist q (φ 0) := φ.symm.dist_eq q (φ 0)
    rw [φ.symm_apply_apply] at h
    rw [h]
    simpa using hq

/-- a piece inside a circle leaves its centre at least one inside -/
lemma centre_far_from_border {R : ℝ≥0} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Circle R) :
    dist (φ 0) 0 + 1 ≤ (R : ℝ) := by
  set c : ℝ² := φ 0 with hcdef
  have hmem : ∀ q : ℝ², dist q c < 1 → q ∈ Circle R := by
    intro q hq
    exact h (by rw [image_circle_one]; exact hq)
  have hRc : ‖c‖ < (R : ℝ) := by
    have hmem0 : c ∈ Circle R := hmem c (by simp)
    rwa [mem_circle_iff] at hmem0
  rw [dist_zero_right]
  have key : ∀ t : ℝ, 0 < t → t < 1 → ‖c‖ + t < (R : ℝ) := by
    intro t ht0 ht1
    by_cases hzero : c = 0
    · rw [hzero, norm_zero, zero_add]
      have hpt : dist (c + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) c < 1 := by
        rw [hzero, zero_add, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0]
        simpa using ht1
      have hc2 : c + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Circle R := hmem _ hpt
      rw [mem_circle_iff, hzero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hc2
      simpa using hc2
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hzero
      have hpt : dist (c + (t / ‖c‖) • c) c < 1 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < t / ‖c‖)]
        field_simp
        linarith
      have hc2 : c + (t / ‖c‖) • c ∈ Circle R := hmem _ hpt
      rw [mem_circle_iff] at hc2
      have hnorm : ‖c + (t / ‖c‖) • c‖ = ‖c‖ + t := by
        rw [show c + (t / ‖c‖) • c = (1 + t / ‖c‖) • c by rw [add_smul, one_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp
      rwa [hnorm] at hc2
  by_contra hlt
  push Not at hlt
  set t : ℝ := ((R : ℝ) - ‖c‖ + 1) / 2 with htdef
  have ht0 : 0 < t := by rw [htdef]; linarith
  have ht1 : t < 1 := by rw [htdef]; linarith
  have hb := key t ht0 ht1
  rw [htdef] at hb
  linarith

/-- two disjoint disks of radius one have centres at least two apart -/
lemma centres_apart {φ ψ : ℝ² ≃ᵢ ℝ²}
    (h : Disjoint (φ '' Circle 1) (ψ '' Circle 1)) :
    2 ≤ dist (φ 0) (ψ 0) := by
  by_contra hlt
  push Not at hlt
  rw [image_circle_one, image_circle_one, disjoint_left] at h
  have hhalf : ‖(2 : ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ (φ 0) (ψ 0)) (φ 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ (φ 0) (ψ 0)) (ψ 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact h hm0 hm1

/-- a disk of radius one about a centre at most `R - 1` from the origin stays in `Circle R` -/
lemma shift_subset_circle {R : ℝ≥0} {v : ℝ²} (h : ‖v‖ + 1 ≤ (R : ℝ)) :
    (IsometryEquiv.addRight v) '' Circle 1 ⊆ Circle R := by
  intro q hq
  have hqv : dist q v < 1 := by
    have h0 : (IsometryEquiv.addRight v) 0 = v := by simp
    rw [image_circle_one, h0] at hq
    simpa using hq
  rw [mem_circle_iff]
  calc ‖q‖ ≤ dist q v + ‖v‖ := by
        rw [dist_eq_norm]
        simpa using norm_add_le (q - v) v
    _ < 1 + ‖v‖ := by linarith
    _ ≤ (R : ℝ) := by linarith [h]

/-- two disks of radius one whose centres are two apart do not meet -/
lemma shift_disjoint {v w : ℝ²} (h : 2 ≤ dist v w) :
    Disjoint ((IsometryEquiv.addRight v) '' Circle 1) ((IsometryEquiv.addRight w) '' Circle 1) := by
  rw [image_circle_one, image_circle_one, disjoint_left]
  intro q hq0 hq1
  have h0 : (IsometryEquiv.addRight v) 0 = v := by simp
  have h1 : (IsometryEquiv.addRight w) 0 = w := by simp
  rw [h0] at hq0
  rw [h1] at hq1
  have hq0' : dist q v < 1 := hq0
  have hq1' : dist q w < 1 := hq1
  have ht := dist_triangle v q w
  rw [dist_comm v q] at ht
  linarith



/-- **Circular pigeonhole**: `n ≥ 2` points on a circle of circumference `2π` include two whose
circular distance is at most `2π/n`. -/
lemma circle_pigeonhole {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ θ i) (hlt : ∀ i, θ i < 2 * Real.pi) :
    ∃ i j : Fin n, i ≠ j ∧ (|θ i - θ j| ≤ 2 * Real.pi / n ∨
      2 * Real.pi - 2 * Real.pi / n ≤ |θ i - θ j|) := by
  classical
  have hpi := Real.pi_pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  set w : ℝ := 2 * Real.pi / n with hw
  have hnw : (n : ℝ) * w = 2 * Real.pi := by
    rw [hw]; field_simp
  set sec : Fin n → ℕ := fun i => ⌊(n : ℝ) * θ i / (2 * Real.pi)⌋₊ with hsec
  have hφ_nonneg : ∀ i, (0:ℝ) ≤ (n : ℝ) * θ i / (2 * Real.pi) := by
    intro i; have := h0 i; positivity
  have hsec_le : ∀ i, (sec i : ℝ) ≤ (n : ℝ) * θ i / (2 * Real.pi) := fun i =>
    Nat.floor_le (hφ_nonneg i)
  have hsec_lt : ∀ i, (n : ℝ) * θ i / (2 * Real.pi) < (sec i : ℝ) + 1 := by
    intro i
    have := Nat.lt_succ_floor ((n : ℝ) * θ i / (2 * Real.pi))
    simpa using this
  have hlow : ∀ i, (sec i : ℝ) * w ≤ θ i := by
    intro i
    have hle : (sec i : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * θ i := by
      have h := hsec_le i
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)] at h
      linarith
    have : ((sec i : ℝ) * (2 * Real.pi)) / n ≤ θ i := by
      rw [div_le_iff₀ hnpos]
      linarith
    rw [hw]
    simpa [mul_div_assoc] using this
  have hup : ∀ i, θ i < (sec i : ℝ) * w + w := by
    intro i
    have hle : (n : ℝ) * θ i < ((sec i : ℝ) + 1) * (2 * Real.pi) := by
      have h := hsec_lt i
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)] at h
      linarith
    have hkey : θ i < (((sec i : ℝ) + 1) * (2 * Real.pi)) / n := by
      rw [lt_div_iff₀ hnpos]
      linarith
    have expand : (((sec i : ℝ) + 1) * (2 * Real.pi)) / n = (sec i : ℝ) * w + w := by
      rw [hw]; field_simp
    rw [expand] at hkey
    exact hkey
  have hsec_lt_n : ∀ i, sec i < n := by
    intro i
    have h1 : (n : ℝ) * θ i / (2 * Real.pi) < n := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
      have := hlt i
      nlinarith
    have h2 : ((sec i : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt (hsec_le i) h1
    exact_mod_cast h2
  set sF : Fin n → Fin n := fun i => ⟨sec i, hsec_lt_n i⟩ with hsF
  by_cases hinj : Function.Injective sF
  · -- the sectors form a permutation: the angles are cyclically ordered by sector
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    haveI := hne
    have hsurj : Function.Surjective sF := Finite.surjective_of_injective hinj
    set σ : Fin n → Fin n := fun k => Function.invFun sF k with hσ
    have hσk : ∀ k, sec (σ k) = k := by
      intro k
      have h := congrArg Fin.val (Function.invFun_eq (hsurj k))
      simpa [hsF] using h
    have hσinj : Function.Injective σ := by
      intro a b hab
      have h1 := congrArg sF hab
      have h2 : sF (σ a) = a := Function.invFun_eq (hsurj a)
      have h3 : sF (σ b) = b := Function.invFun_eq (hsurj b)
      rw [h2, h3] at h1
      exact h1
    -- the sector of `σ k` is `k`, so the angles increase with the sector index
    have hpos' : (0:ℝ) < w := by
      rw [hw]; positivity
    have hmono : ∀ k l : Fin n, (k : ℕ) < (l : ℕ) → θ (σ k) ≤ θ (σ l) := by
      intro k l hkl
      have ha := hup (σ k)
      have hb := hlow (σ l)
      rw [hσk k] at ha
      rw [hσk l] at hb
      have hkl' : ((k : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by
        have : (k : ℕ) + 1 ≤ (l : ℕ) := hkl
        exact_mod_cast this
      nlinarith [ha, hb, hkl', hpos']
    -- the ℕ-indexed sequence of angles in sector order
    set G : ℕ → ℝ := fun k => if h : k < n then θ (σ ⟨k, h⟩) else θ (σ ⟨0, by omega⟩) with hG
    have hG_eq : ∀ k (h : k < n), G k = θ (σ ⟨k, h⟩) := by
      intro k h; simp only [hG, dif_pos h]
    have hG0 : G 0 = θ (σ ⟨0, by omega⟩) := hG_eq 0 (by omega)
    have hGm : ∀ k, k + 1 < n → G k ≤ G (k+1) := by
      intro k hk
      rw [hG_eq k (by omega), hG_eq (k+1) hk]
      exact hmono ⟨k, by omega⟩ ⟨k+1, hk⟩ (by simp)
    -- telescoping: the `n` gaps around the cycle sum to `2π`
    set W : ℝ := G 0 + 2 * Real.pi - G (n - 1) with hW
    have hGlast : G (n - 1) = θ (σ ⟨n - 1, by omega⟩) := hG_eq (n-1) (by omega)
    have htel : (∑ k ∈ Finset.range (n - 1), (G (k+1) - G k)) = G (n - 1) - G 0 :=
      Finset.sum_range_sub G (n - 1)
    have hsum : (∑ k ∈ Finset.range (n - 1), (G (k+1) - G k)) + W = 2 * Real.pi := by
      rw [htel, hW]; ring
    have hgap_nonneg : ∀ k ∈ Finset.range (n - 1), 0 ≤ G (k+1) - G k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have := hGm k (by omega)
      linarith
    have hW_nonneg : 0 ≤ W := by
      have hb := hup (σ ⟨n - 1, by omega⟩)
      rw [hσk ⟨n - 1, by omega⟩] at hb
      have hG0nonneg : 0 ≤ G 0 := by rw [hG0]; exact h0 _
      have hcast : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
        have h1n : 1 ≤ n := by omega
        push_cast [Nat.cast_sub h1n]
        ring
      rw [hcast] at hb
      rw [hW, hGlast]
      nlinarith [hb, hnw, hG0nonneg]
    -- pigeonhole on the `n` gaps
    have hsome : (∃ k ∈ Finset.range (n - 1), G (k+1) - G k ≤ w) ∨ W ≤ w := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have hstrict : (∑ k ∈ Finset.range (n - 1), (G (k+1) - G k)) + W
          > (∑ k ∈ Finset.range (n - 1), w) + w := by
        apply add_lt_add
        · apply Finset.sum_lt_sum_of_nonempty
          · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
          · intro k hk
            exact h1 k hk
        · exact h2
      rw [hsum] at hstrict
      have hcount : (∑ k ∈ Finset.range (n - 1), w) + w = (n : ℝ) * w := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          have : 1 ≤ n := by omega
          push_cast [Nat.cast_sub this]
          ring
        nlinarith
      rw [hcount, hnw] at hstrict
      exact lt_irrefl _ hstrict
    rcases hsome with ⟨k, hk, hkw⟩ | hkw
    · -- a linear gap
      rw [Finset.mem_range] at hk
      refine ⟨σ ⟨k, by omega⟩, σ ⟨k+1, by omega⟩, ?_, Or.inl ?_⟩
      · intro h
        have := congrArg Fin.val (hσinj h)
        simp at this
      · rw [hG_eq k (by omega), hG_eq (k+1) (by omega)] at hkw
        have hnn := hGm k (by omega)
        rw [hG_eq k (by omega), hG_eq (k+1) (by omega)] at hnn
        rw [abs_sub_le_iff]
        constructor <;> linarith
    · -- the wrapping gap
      refine ⟨σ ⟨n - 1, by omega⟩, σ ⟨0, by omega⟩, ?_, Or.inr ?_⟩
      · intro h
        have := congrArg Fin.val (hσinj h)
        simp at this
        omega
      · rw [hW, hG0, hGlast] at hkw
        have hdiff : 2 * Real.pi - w ≤ θ (σ ⟨n - 1, by omega⟩) - θ (σ ⟨0, by omega⟩) := by
          linarith
        have hnonneg : 0 ≤ θ (σ ⟨n - 1, by omega⟩) - θ (σ ⟨0, by omega⟩) := by
          nlinarith [hnw, hn1, hpos']
        rw [abs_of_nonneg hnonneg]
        exact hdiff
  · -- two angles in one sector
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hsec_eq, hij⟩ := hinj
    have hsec_eq' : sec i = sec j := by
      have := congrArg Fin.val hsec_eq
      simpa [hsF] using this
    refine ⟨i, j, hij, Or.inl ?_⟩
    have hui := hup i
    have hlj := hlow j
    have huj := hup j
    have hli := hlow i
    rw [hsec_eq'] at hui hli
    rw [abs_sub_le_iff]
    constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **Six centres need radius two**: `n ≥ 6` centres of norm at most `ρ`, pairwise two apart, force
`ρ ≥ 2`. Two of them subtend an angle of at most `2π/n ≤ π/3`, and then their distance squared is
`r² + s² - 2rs cos ≤ r² + s² - rs ≤ ρ²`. -/
lemma circle_six {n : ℕ} (hn : 6 ≤ n) {ρ : ℝ} {c : Fin n → ℝ²}
    (hρ : ∀ i, ‖c i‖ ≤ ρ) (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) : 2 ≤ ρ := by
  have hpi := Real.pi_pos
  by_cases hO : ∃ i, c i = 0
  · obtain ⟨i, hi⟩ := hO
    set j : Fin n := if h : (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ with hjdef
    have hji : j ≠ i := by
      intro h
      have hv : (j : ℕ) = (i : ℕ) := congrArg Fin.val h
      by_cases hi0 : (i : ℕ) = 0
      · rw [hjdef, dif_pos hi0] at hv; simp at hv; omega
      · rw [hjdef, dif_neg hi0] at hv; simp at hv; omega
    have h := hsep j i hji
    rw [hi, dist_zero_right] at h
    have := hρ j
    linarith
  · push Not at hO
    set z : Fin n → ℂ := fun i => Complex.mk (c i 0) (c i 1) with hz
    have hzne : ∀ i, z i ≠ 0 := by
      intro i h
      apply hO i
      have h0 : (c i 0) = 0 := by
        have := congrArg Complex.re h
        simpa [hz] using this
      have h1 : (c i 1) = 0 := by
        have := congrArg Complex.im h
        simpa [hz] using this
      have hnn : ‖c i‖ = 0 := by
        have h3 := norm_sq_eq_coords (c i)
        rw [h0, h1] at h3
        nlinarith [norm_nonneg (c i)]
      exact norm_eq_zero.mp hnn
    have hznorm : ∀ i, ‖z i‖ = ‖c i‖ := by
      intro i
      have h1 : ‖z i‖ ^ 2 = (c i 0) ^ 2 + (c i 1) ^ 2 := by
        have h := Complex.normSq_eq_norm_sq (z i)
        rw [Complex.normSq_apply] at h
        simp only [hz, Complex.ofReal_re, Complex.ofReal_im] at h
        linarith [h]
      have h2 := norm_sq_eq_coords (c i)
      nlinarith [norm_nonneg (z i), norm_nonneg (c i)]
    set a : Fin n → ℝ := fun i => (z i).arg with ha
    have harg_lo : ∀ i, -Real.pi < a i := fun i => Complex.neg_pi_lt_arg _
    have harg_hi : ∀ i, a i ≤ Real.pi := fun i => Complex.arg_le_pi _
    set θ : Fin n → ℝ := fun i => if a i < 0 then a i + 2 * Real.pi else a i with hθ
    have hθ0 : ∀ i, 0 ≤ θ i := by
      intro i
      by_cases h : a i < 0
      · simp only [hθ, h, if_true]; linarith [harg_lo i]
      · simp only [hθ, h, if_false]; push Not at h; linarith
    have hθ2 : ∀ i, θ i < 2 * Real.pi := by
      intro i
      by_cases h : a i < 0
      · simp only [hθ, h, if_true]; linarith [harg_lo i]
      · simp only [hθ, h, if_false]; push Not at h; linarith [harg_hi i]
    obtain ⟨i, j, hij, hcase⟩ := circle_pigeonhole (by omega : 2 ≤ n) θ hθ0 hθ2
    have hcos_eq : Real.cos (a i - a j) = Real.cos (θ i - θ j) := by
      have key : θ i - θ j = (a i - a j) ∨ θ i - θ j = (a i - a j) + 2 * Real.pi ∨
          θ i - θ j = (a i - a j) - 2 * Real.pi := by
        by_cases hi : a i < 0 <;> by_cases hj : a j < 0
        · left
          simp only [hθ, hi, hj, if_true, if_false]
          ring
        · right; left
          simp only [hθ, hi, hj, if_true, if_false]
          ring
        · right; right
          simp only [hθ, hi, hj, if_true, if_false]
          ring
        · left
          simp only [hθ, hi, hj, if_true, if_false]
      rcases key with h | h | h
      · rw [h]
      · rw [h, Real.cos_add_two_pi]
      · rw [h, Real.cos_sub_two_pi]
    have hw : 2 * Real.pi / n ≤ Real.pi / 3 := by
      have hn6 : (6:ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0:ℝ) < n := by linarith
      rw [div_le_iff₀ hnpos]
      nlinarith [hpi, hn6]
    have hwpi : 2 * Real.pi / n ≤ Real.pi := by
      have hn6 : (6:ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0:ℝ) < n := by linarith
      rw [div_le_iff₀ hnpos]
      nlinarith [hpi, hn6]
    have hcos_ge : 1 / 2 ≤ Real.cos (a i - a j) := by
      rw [hcos_eq]
      set d : ℝ := θ i - θ j with hd
      have hd1 : -(2 * Real.pi) < d := by rw [hd]; linarith [hθ0 i, hθ2 j]
      have hd2 : d < 2 * Real.pi := by rw [hd]; linarith [hθ0 j, hθ2 i]
      have habs : |d| < 2 * Real.pi := abs_lt.mpr ⟨hd1, hd2⟩
      have hmono : Real.cos (2 * Real.pi / n) ≤ Real.cos |d| := by
        rcases hcase with hc | hc
        · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) hwpi hc
        · have hzero : 0 ≤ 2 * Real.pi - |d| := by linarith
          have hle : 2 * Real.pi - |d| ≤ 2 * Real.pi / n := by linarith
          rw [← Real.cos_two_pi_sub |d|]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hzero hwpi hle
      rw [Real.cos_abs] at hmono
      have hw1 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi / n) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hpi] : Real.pi / 3 ≤ Real.pi) hw
      rw [Real.cos_pi_div_three] at hw1
      linarith [hmono, hw1]
    have hdot : ‖c i‖ * ‖c j‖ / 2 ≤ dot (c i) (c j) := by
      rw [dot]
      have hci : (c i 0) = ‖c i‖ * Real.cos (a i) := by
        have h := Complex.norm_mul_cos_arg (z i)
        simp only [hz, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hznorm i] at h
        linarith [h]
      have hsi : (c i 1) = ‖c i‖ * Real.sin (a i) := by
        have h := Complex.norm_mul_sin_arg (z i)
        simp only [hz, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hznorm i] at h
        linarith [h]
      have hcj : (c j 0) = ‖c j‖ * Real.cos (a j) := by
        have h := Complex.norm_mul_cos_arg (z j)
        simp only [hz, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hznorm j] at h
        linarith [h]
      have hsj : (c j 1) = ‖c j‖ * Real.sin (a j) := by
        have h := Complex.norm_mul_sin_arg (z j)
        simp only [hz, Complex.ofReal_re, Complex.ofReal_im] at h
        rw [hznorm j] at h
        linarith [h]
      rw [hci, hsi, hcj, hsj]
      have hcs : 1 / 2 ≤ Real.cos (a i) * Real.cos (a j) + Real.sin (a i) * Real.sin (a j) := by
        rw [← Real.cos_sub]
        exact hcos_ge
      have hnn : (0:ℝ) ≤ ‖c i‖ * ‖c j‖ := by positivity
      have hprod := mul_nonneg hnn (by linarith : (0:ℝ) ≤ Real.cos (a i) * Real.cos (a j)
        + Real.sin (a i) * Real.sin (a j) - 1 / 2)
      nlinarith [hprod]
    have hd : 2 ≤ dist (c i) (c j) := hsep i j hij
    have hdsq : dist (c i) (c j) ^ 2 ≤ ρ ^ 2 := by
      rw [dist_sq_dot]
      have h1 : ‖c i‖ ≤ ρ := hρ i
      have h2 : ‖c j‖ ≤ ρ := hρ j
      have hi0 : (0:ℝ) ≤ ‖c i‖ := norm_nonneg _
      have hj0 : (0:ℝ) ≤ ‖c j‖ := norm_nonneg _
      nlinarith [hdot, h1, h2, hi0, hj0,
        mul_nonneg hi0 hj0,
        mul_nonneg (by linarith : (0:ℝ) ≤ ρ - ‖c i‖) (by linarith : (0:ℝ) ≤ ρ - ‖c j‖),
        mul_nonneg hi0 (by linarith : (0:ℝ) ≤ ρ - ‖c i‖),
        mul_nonneg hj0 (by linarith : (0:ℝ) ≤ ρ - ‖c j‖)]
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hρ i)
    nlinarith [hd, hdsq, hρ0]


set_option maxHeartbeats 1000000 in
/-- six circles of radius one fit in a circle of radius three, optimally -/
theorem cirincir_6_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 6 (Circle 1) (Circle (Real.toNNReal s)))} 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · -- the six corners of a regular hexagon of circumradius two
    have hcoe : (Real.toNNReal 3 : ℝ) = 3 := by
      rw [Real.coe_toNNReal _ (by norm_num)]
    set px : Fin 6 → ℝ := ![2, 1, -1, -2, -1, 1] with hpx
    set py : Fin 6 → ℝ := ![0, √3, √3, 0, -√3, -√3] with hpy
    set pos : Fin 6 → ℝ² := fun i =>
      EuclideanSpace.single (0 : Fin 2) (px i) + EuclideanSpace.single (1 : Fin 2) (py i) with hpos
    have hcoordX : ∀ i : Fin 6, pos i 0 = px i := by
      intro i; simp [hpos, PiLp.add_apply]
    have hcoordY : ∀ i : Fin 6, pos i 1 = py i := by
      intro i; simp [hpos, PiLp.add_apply]
    have hnorm : ∀ i : Fin 6, ‖pos i‖ ≤ 2 := by
      intro i
      have h2 : ‖pos i‖ ^ 2 = (px i) ^ 2 + (py i) ^ 2 := by
        rw [norm_sq_eq_coords, hcoordX, hcoordY]
      have h4 : (px i) ^ 2 + (py i) ^ 2 ≤ 4 := by
        rw [hpx, hpy]
        fin_cases i <;> simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      nlinarith [norm_nonneg (pos i), h2, h4]
    have hdist : ∀ i j : Fin 6, i ≠ j → 2 ≤ dist (pos i) (pos j) := by
      intro i j hij
      have h2 : dist (pos i) (pos j) ^ 2 = (px i - px j) ^ 2 + (py i - py j) ^ 2 := by
        simp only [dist_sq_eq, hcoordX, hcoordY]
      have h4 : 4 ≤ (px i - px j) ^ 2 + (py i - py j) ^ 2 := by
        rw [hpx, hpy]
        fin_cases i <;> fin_cases j <;> simp <;>
          first
            | exact absurd rfl hij
            | nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      nlinarith [h2, h4, (dist_nonneg : (0:ℝ) ≤ dist (pos i) (pos j))]
    refine ⟨{
      embeddings := fun i => IsometryEquiv.addRight (pos i)
      disjoint := ?_
      inside := ?_ }⟩
    · intro i j hij
      exact shift_disjoint (hdist i j hij)
    · intro i
      apply shift_subset_circle
      rw [hcoe]
      have := hnorm i
      linarith
  · -- the lower bound
    intro s hs
    rcases hs with ⟨P⟩
    by_cases hs0 : 0 ≤ s
    · rw [← Real.coe_toNNReal s hs0]
      have hrel : ∀ i : Fin 6, ‖P.embeddings i 0‖ + 1 ≤ (s.toNNReal : ℝ) := by
        intro i
        have h := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings i) (P.inside i)
        rwa [dist_zero_right] at h
      have h2 := circle_six (n := 6) le_rfl (ρ := (s.toNNReal : ℝ) - 1)
        (fun i => by have h := hrel i; linarith)
        (fun i j hij => centres_apart (P.disjoint hij))
      linarith
    · push Not at hs0
      have hzero : (Real.toNNReal s : ℝ) = 0 := by
        rw [Real.toNNReal_of_nonpos (le_of_lt hs0)]
        simp
      have h := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings 0) (P.inside 0)
      rw [hzero, dist_zero_right] at h
      have hnn := norm_nonneg (P.embeddings 0 0)
      linarith

set_option maxHeartbeats 1000000 in
/-- seven circles of radius one fit in a circle of radius three, optimally -/
theorem cirincir_7_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 7 (Circle 1) (Circle (Real.toNNReal s)))} 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · -- a hexagon of circumradius two with a circle at the centre
    have hcoe : (Real.toNNReal 3 : ℝ) = 3 := by
      rw [Real.coe_toNNReal _ (by norm_num)]
    set px : Fin 7 → ℝ := ![2, 1, -1, -2, -1, 1, 0] with hpx
    set py : Fin 7 → ℝ := ![0, √3, √3, 0, -√3, -√3, 0] with hpy
    set pos : Fin 7 → ℝ² := fun i =>
      EuclideanSpace.single (0 : Fin 2) (px i) + EuclideanSpace.single (1 : Fin 2) (py i) with hpos
    have hcoordX : ∀ i : Fin 7, pos i 0 = px i := by
      intro i; simp [hpos, PiLp.add_apply]
    have hcoordY : ∀ i : Fin 7, pos i 1 = py i := by
      intro i; simp [hpos, PiLp.add_apply]
    have hnorm : ∀ i : Fin 7, ‖pos i‖ ≤ 2 := by
      intro i
      have h2 : ‖pos i‖ ^ 2 = (px i) ^ 2 + (py i) ^ 2 := by
        rw [norm_sq_eq_coords, hcoordX, hcoordY]
      have h4 : (px i) ^ 2 + (py i) ^ 2 ≤ 4 := by
        rw [hpx, hpy]
        fin_cases i <;> simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      nlinarith [norm_nonneg (pos i), h2, h4]
    have hdist : ∀ i j : Fin 7, i ≠ j → 2 ≤ dist (pos i) (pos j) := by
      intro i j hij
      have h2 : dist (pos i) (pos j) ^ 2 = (px i - px j) ^ 2 + (py i - py j) ^ 2 := by
        simp only [dist_sq_eq, hcoordX, hcoordY]
      have h4 : 4 ≤ (px i - px j) ^ 2 + (py i - py j) ^ 2 := by
        rw [hpx, hpy]
        fin_cases i <;> fin_cases j <;> simp <;>
          first
            | exact absurd rfl hij
            | nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      nlinarith [h2, h4, (dist_nonneg : (0:ℝ) ≤ dist (pos i) (pos j))]
    refine ⟨{
      embeddings := fun i => IsometryEquiv.addRight (pos i)
      disjoint := ?_
      inside := ?_ }⟩
    · intro i j hij
      exact shift_disjoint (hdist i j hij)
    · intro i
      apply shift_subset_circle
      rw [hcoe]
      have := hnorm i
      linarith
  · intro s hs
    rcases hs with ⟨P⟩
    by_cases hs0 : 0 ≤ s
    · rw [← Real.coe_toNNReal s hs0]
      have hrel : ∀ i : Fin 7, ‖P.embeddings i 0‖ + 1 ≤ (s.toNNReal : ℝ) := by
        intro i
        have h := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings i) (P.inside i)
        rwa [dist_zero_right] at h
      have h2 := circle_six (n := 7) (by norm_num) (ρ := (s.toNNReal : ℝ) - 1)
        (fun i => by have h := hrel i; linarith)
        (fun i j hij => centres_apart (P.disjoint hij))
      linarith
    · push Not at hs0
      have hzero : (Real.toNNReal s : ℝ) = 0 := by
        rw [Real.toNNReal_of_nonpos (le_of_lt hs0)]
        simp
      have h := centre_far_from_border (R := s.toNNReal) (φ := P.embeddings 0) (P.inside 0)
      rw [hzero, dist_zero_right] at h
      have hnn := norm_nonneg (P.embeddings 0 0)
      linarith

end SquarePacking
