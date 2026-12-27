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
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Tactic

@[expose] public section

open Set Metric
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

/-- A domino, the rectangle of sides `2 * side` and `side`, without its border. -/
def Domino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < side}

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

lemma mem_circle_one (p : ℝ²) : p ∈ Circle 1 ↔ dist p 0 < 1 := by
  rw [Circle, mem_ofPred_eq, NNReal.coe_one, one_pow, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' zero_lt_one]
  simp only [Real.norm_eq_abs, sq_abs, one_pow]

lemma image_circle_one (φ : ℝ² ≃ᵢ ℝ²) : φ '' Circle 1 = {q | dist q (φ 0) < 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_circle_one] at hp
    rw [mem_ofPred_eq, φ.dist_eq]
    exact hp
  · intro hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [mem_circle_one]
    have h : dist (φ.symm q) (φ.symm (φ 0)) = dist q (φ 0) := φ.symm.dist_eq q (φ 0)
    rw [φ.symm_apply_apply] at h
    rw [h]
    exact hq

lemma norm_single (a : ℝ) (i : Fin 2) : ‖EuclideanSpace.single i a‖ = |a| := by
  simp

lemma dist_eq_sqrt (q c : ℝ²) :
    dist q c = Real.sqrt ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

lemma coord_le_dist (q c : ℝ²) (j : Fin 2) : |q j - c j| ≤ dist q c := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p := 2) (x := q - c) (i := j)
  simpa [PiLp.sub_apply] using this

/-- two distinct disks of a packing have centres at distance at least two -/
lemma two_centres_apart {n : ℕ} {S : Set ℝ²} (P : Packing n (Circle 1) S) {i j : Fin n}
    (hij : i ≠ j) : 2 ≤ dist ((P.embeddings i) 0) ((P.embeddings j) 0) := by
  by_contra h
  push_neg at h
  have hd : Disjoint ((P.embeddings i) '' Circle 1) ((P.embeddings j) '' Circle 1) :=
    P.disjoint hij
  rw [image_circle_one, image_circle_one, disjoint_left] at hd
  have hhalf : ‖(2:ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ ((P.embeddings i) 0) ((P.embeddings j) 0)) ((P.embeddings i) 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ ((P.embeddings i) 0) ((P.embeddings j) 0)) ((P.embeddings j) 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact hd hm0 hm1

/-- containment forces the centre of the disk to be at distance one from each side -/
lemma domino_contain_ineqs {side : ℝ} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Domino side) :
    1 ≤ (φ 0) 0 ∧ (φ 0) 0 ≤ 2 * side - 1 ∧ 1 ≤ (φ 0) 1 ∧ (φ 0) 1 ≤ side - 1 := by
  have hmem : ∀ q : ℝ², dist q (φ 0) < 1 → q ∈ Domino side := by
    intro q hq
    exact h (by rw [image_circle_one]; exact hq)
  have hc : (φ 0) ∈ Domino side := hmem _ (by simp)
  obtain ⟨hc0, hc2s, hc1, hcs⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (1 - (φ 0) 0) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (0 : Fin 2) (-(1 - ε))‖ = 1 - ε := by
      rw [norm_single, abs_neg, abs_of_pos (by linarith)]
    have hq : (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) ∈ Domino side := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      linarith
    have hval : (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) 0 = (φ 0) 0 + -(1 - ε) := by
      simp
    have hpos : 0 < (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) 0 := hq.1
    rw [hval] at hpos
    linarith
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (2 * side - (φ 0) 0 + 1) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (0 : Fin 2) ε‖ = ε := by
      rw [norm_single, abs_of_pos hε0]
    have hq : (φ 0 + EuclideanSpace.single (0 : Fin 2) ε) ∈ Domino side := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      exact hε1
    have hval : (φ 0 + EuclideanSpace.single (0 : Fin 2) ε) 0 = (φ 0) 0 + ε := by
      simp
    have hlt2 : (φ 0 + EuclideanSpace.single (0 : Fin 2) ε) 0 < 2 * side := hq.2.1
    rw [hval] at hlt2
    rw [hεdef] at hlt2
    linarith
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (1 - (φ 0) 1) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (1 : Fin 2) (-(1 - ε))‖ = 1 - ε := by
      rw [norm_single, abs_neg, abs_of_pos (by linarith)]
    have hq : (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) ∈ Domino side := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      linarith
    have hval : (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) 1 = (φ 0) 1 + -(1 - ε) := by
      simp
    have hpos : 0 < (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) 1 := hq.2.2.1
    rw [hval] at hpos
    linarith
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (side - (φ 0) 1 + 1) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (1 : Fin 2) ε‖ = ε := by
      rw [norm_single, abs_of_pos hε0]
    have hq : (φ 0 + EuclideanSpace.single (1 : Fin 2) ε) ∈ Domino side := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      exact hε1
    have hval : (φ 0 + EuclideanSpace.single (1 : Fin 2) ε) 1 = (φ 0) 1 + ε := by
      simp
    have hlt2 : (φ 0 + EuclideanSpace.single (1 : Fin 2) ε) 1 < side := hq.2.2.2
    rw [hval] at hlt2
    rw [hεdef] at hlt2
    linarith

/-- a disk of radius one about a centre one from each side stays in the domino -/
lemma disk_in_domino {side : ℝ} {c : ℝ²}
    (h1 : 1 ≤ c 0) (h2 : c 0 ≤ 2 * side - 1) (h3 : 1 ≤ c 1) (h4 : c 1 ≤ side - 1) :
    (IsometryEquiv.addRight c) '' Circle 1 ⊆ Domino side := by
  intro q hq
  rw [image_circle_one] at hq
  have hq' : dist q c < 1 := by simpa using hq
  have hx : |q 0 - c 0| < 1 := lt_of_le_of_lt (coord_le_dist q c 0) hq'
  have hy : |q 1 - c 1| < 1 := lt_of_le_of_lt (coord_le_dist q c 1) hq'
  rw [abs_lt] at hx hy
  constructor
  · linarith [hx.1]
  constructor
  · linarith [hx.2]
  constructor
  · linarith [hy.1]
  · linarith [hy.2]

/-- two disks whose centres are two apart are disjoint -/
lemma circle_images_disjoint {c d : ℝ²} (hd : 2 ≤ dist c d) :
    Disjoint ((IsometryEquiv.addRight c) '' Circle 1) ((IsometryEquiv.addRight d) '' Circle 1) := by
  rw [image_circle_one, image_circle_one, disjoint_left]
  intro q hq0 hq1
  have h0 : dist q c < 1 := by simpa using hq0
  have h1 : dist q d < 1 := by simpa using hq1
  have ht := dist_triangle c q d
  rw [dist_comm c q] at ht
  linarith


/-- `n` reals pairwise at least `g` apart inside `[A, B]` leave at least `(n - 1) * g` of room -/
lemma finset_span {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ) {g : ℝ} (hg : 0 ≤ g) :
    ∀ A B : ℝ, A ≤ B → (∀ a ∈ s, A ≤ x a) → (∀ a ∈ s, x a ≤ B) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → g ≤ |x a - x b|) → ((s.card : ℝ) - 1) * g ≤ B - A := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro A B hAB hA hB h
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero, zero_sub]
      nlinarith
    · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s x hne
      set s' := s.erase m with hs'
      have hcard' : s'.card + 1 = s.card := Finset.card_erase_add_one hm
      rcases s'.eq_empty_or_nonempty with he | hne'
      · have hc : s.card = 1 := by rw [← hcard', he, Finset.card_empty]
        rw [hc]
        push_cast
        nlinarith [hA m hm, hB m hm]
      · have hgt : ∀ b ∈ s', x m + g ≤ x b := by
          intro b hb
          have hbt : b ∈ s := Finset.mem_of_mem_erase hb
          have hbne : b ≠ m := Finset.ne_of_mem_erase hb
          have hg' := h b hbt m hm hbne
          have hmb : x m ≤ x b := hmin b hbt
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x b - x m)] at hg'
          linarith
        obtain ⟨b0, hb0⟩ := hne'
        have hb0B : x b0 ≤ B := hB b0 (Finset.mem_of_mem_erase hb0)
        have hmB : x m + g ≤ B := by linarith [hgt b0 hb0]
        have ih' := ih s' (Finset.erase_ssubset hm) (x m + g) B hmB
          (fun a ha => by linarith [hgt a ha])
          (fun a ha => hB a (Finset.mem_of_mem_erase ha))
          (fun a ha b hb hab => h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
        have hcard'' : ((s.card : ℝ) - 1) * g = ((s'.card : ℝ) - 1) * g + g := by
          rw [← hcard']; push_cast; ring
        have hAm : A ≤ x m := hA m hm
        linarith

/-- `n` unit circles in a domino of long side `s >= 2` and height at most two need
`(n - 1) * sqrt (4 - H^2) <= 2 * H + 2` in the long direction, `H = s - 2` -/
lemma cirindom_row_bound {n : ℕ} {side : ℝ} (P : Packing n (Circle 1) (Domino side))
    (hn : 1 ≤ n) (hH2 : side - 2 ≤ 2) :
    ((n : ℝ) - 1) * Real.sqrt (4 - (side - 2) ^ 2) ≤ 2 * (side - 2) + 2 := by
  have i0 : Fin n := ⟨0, hn⟩
  have b0 := domino_contain_ineqs (P.inside i0)
  have hH0 : 0 ≤ side - 2 := by linarith [b0.2.2.1, b0.2.2.2]
  have hgnn : 0 ≤ Real.sqrt (4 - (side - 2) ^ 2) := Real.sqrt_nonneg _
  have hgap : ∀ i j : Fin n, i ≠ j →
      Real.sqrt (4 - (side - 2) ^ 2) ≤
        |((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0| := by
    intro i j hij
    have hd := two_centres_apart P hij
    have d0 := domino_contain_ineqs (P.inside i)
    have d1 := domino_contain_ineqs (P.inside j)
    set dy : ℝ := ((P.embeddings i) 0) 1 - ((P.embeddings j) 0) 1 with hdy
    have hyle : |dy| ≤ side - 2 := by
      rw [abs_le]
      constructor <;> simp only [hdy] <;> linarith [d0.2.2.1, d0.2.2.2, d1.2.2.1, d1.2.2.2]
    have hy2 : dy ^ 2 ≤ (side - 2) ^ 2 := by
      nlinarith [sq_abs dy, hyle, hH0, abs_nonneg dy]
    have hs : dist ((P.embeddings i) 0) ((P.embeddings j) 0) ^ 2
        = (((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0) ^ 2 + dy ^ 2 := by
      rw [dist_eq_sqrt, hdy]
      rw [Real.sq_sqrt (by positivity)]
    have h4 : 4 - (side - 2) ^ 2 ≤ (((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0) ^ 2 := by
      have h : (4:ℝ) ≤ (((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0) ^ 2 + dy ^ 2 := by
        rw [← hs]
        nlinarith
      linarith
    have h := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq_eq_abs] at h
  have hmain := finset_span Finset.univ (fun i : Fin n => ((P.embeddings i) 0) 0) hgnn
    (1 : ℝ) (2 * side - 1) (by linarith)
    (fun a _ => (domino_contain_ineqs (P.inside a)).1)
    (fun a _ => (domino_contain_ineqs (P.inside a)).2.1)
    (fun a _ b _ hab => hgap a b hab)
  have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
  have := hmain
  rw [hcard] at this
  linarith


/-- the one-row arrangement: `n` centres alternating between `y = 1` and `y = 1 + H` -/
lemma cirindom_arrangement {n : ℕ} (hn : 1 ≤ n) {H G : ℝ} (hH0 : 0 ≤ H) (hG1 : 1 ≤ G)
    (hkey : G ^ 2 + H ^ 2 = 4) (hspan : ((n : ℝ) - 1) * G = 2 * H + 2) :
    Nonempty (Packing n (Circle 1) (Domino (H + 2))) := by
  let c : Fin n → ℝ² := fun i =>
    EuclideanSpace.single (0 : Fin 2) (1 + ((i : ℕ) : ℝ) * G) +
      EuclideanSpace.single (1 : Fin 2) (1 + (if (i : ℕ) % 2 = 0 then 0 else H))
  have hc0 : ∀ i : Fin n, (c i) 0 = 1 + ((i : ℕ) : ℝ) * G := by
    intro i; simp [c]
  have hc1 : ∀ i : Fin n, (c i) 1 = 1 + (if (i : ℕ) % 2 = 0 then 0 else H) := by
    intro i; simp [c]
  -- the x gap
  have hxgap : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      |(c i) 0 - (c j) 0| = (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * G := by
    intro i j hij
    rw [hc0 i, hc0 j]
    have hle : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast le_of_lt hij
    rw [abs_of_nonpos (by nlinarith [hG1] : 1 + ((i : ℕ) : ℝ) * G - (1 + ((j : ℕ) : ℝ) * G) ≤ 0)]
    ring
  have hdist_left : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → 2 ≤ dist (c i) (c j) := by
    intro i j hlt
    have hle := coord_le_dist (c i) (c j) 0
    rw [hxgap i j hlt] at hle
    by_cases hfar : 2 ≤ ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)
    · nlinarith [hG1]
    · -- adjacent: the heights differ by exactly H
      have hj : (j : ℕ) = (i : ℕ) + 1 := by
        by_cases h2 : (i : ℕ) + 1 < (j : ℕ)
        · exfalso
          apply hfar
          have h4 : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
          have h3 : ((i : ℕ) : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h4
          linarith
        · omega
      have hadj : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) = 1 := by
        rw [hj]; push_cast; ring
      have hsq : dist (c i) (c j) ^ 2 = 4 := by
        rw [dist_eq_sqrt, hc0 i, hc0 j, hc1 i, hc1 j]
        have hx2 : (1 + ((i : ℕ) : ℝ) * G - (1 + ((j : ℕ) : ℝ) * G)) ^ 2 = G ^ 2 := by
          have h : ((i : ℕ) : ℝ) * G - ((j : ℕ) : ℝ) * G = -G := by nlinarith [hadj]
          nlinarith [h]
        have hy2 : (1 + (if ((i : ℕ)) % 2 = 0 then 0 else H) -
            (1 + (if ((j : ℕ)) % 2 = 0 then 0 else H))) ^ 2 = H ^ 2 := by
          have hp : (((i : ℕ)) % 2 = 0) ↔ ¬ (((j : ℕ)) % 2 = 0) := by omega
          by_cases hk : ((i : ℕ)) % 2 = 0
          · rw [if_pos hk, if_neg (hp.mp hk)]
            ring
          · rw [if_neg hk, if_pos (by omega : ((j : ℕ)) % 2 = 0)]
            ring
        rw [hx2, hy2, Real.sq_sqrt (by positivity)]
        linarith
      have hnn : 0 ≤ dist (c i) (c j) := dist_nonneg
      nlinarith
  have hdist : ∀ i j : Fin n, i ≠ j → 2 ≤ dist (c i) (c j) := by
    intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdist_left i j h
    · rw [dist_comm]
      exact hdist_left j i h

  -- the bounds
  have hbd : ∀ i : Fin n, 1 ≤ (c i) 0 ∧ (c i) 0 ≤ 2 * (H + 2) - 1 ∧
      1 ≤ (c i) 1 ∧ (c i) 1 ≤ (H + 2) - 1 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h : (i : ℕ) + 1 ≤ n := i.isLt
      have h3 : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
      linarith
    have hi0 : (0:ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG0 : (0:ℝ) ≤ G := by linarith
    have hcast : ((i : ℕ) : ℝ) * G ≤ ((n : ℝ) - 1) * G :=
      mul_le_mul_of_nonneg_right hi hG0
    constructor
    · rw [hc0 i]; linarith [mul_nonneg hi0 hG0]
    constructor
    · rw [hc0 i]
      nlinarith
    constructor
    · rw [hc1 i]; split <;> linarith
    · rw [hc1 i]; split <;> linarith
  refine ⟨{
    embeddings := fun i => IsometryEquiv.addRight (c i)
    disjoint := fun i j hij => circle_images_disjoint (hdist i j hij)
    inside := fun i => disk_in_domino (hbd i).1 (hbd i).2.1 (hbd i).2.2.1 (hbd i).2.2.2 }⟩

/-- the bound: 6 unit circles in a domino need a long side of `54 / 29 + 20 * √7 / 29` -/
theorem cirindom_6_lower_bound :
    (54 / 29 + 20 * √7 / 29) ∈ lowerBounds {s : ℝ | Nonempty (Packing 6 (Circle 1) (Domino s))} := by
  intro side hside
  obtain ⟨P⟩ := hside
  have b0 := domino_contain_ineqs (P.inside 0)
  have hside2 : 2 ≤ side := by linarith [b0.2.2.1, b0.2.2.2]
  have hsrad : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsrad0 : (0:ℝ) ≤ √7 := Real.sqrt_nonneg 7
  by_cases hbig : 4 ≤ side
  · have hle : √7 ≤ 31 / 10 := by nlinarith
    linarith
  have hH0 : 0 ≤ side - 2 := by linarith
  have hrow := cirindom_row_bound P (by norm_num : 1 ≤ 6) (by linarith : side - 2 ≤ 2)
  set H := side - 2 with hHdef
  have hgnn : 0 ≤ Real.sqrt (4 - H ^ 2) := Real.sqrt_nonneg _
  have hg2 : Real.sqrt (4 - H ^ 2) ^ 2 = 4 - H ^ 2 := Real.sq_sqrt (by nlinarith)
  have hmul : ((6 : ℝ) - 1) * Real.sqrt (4 - H ^ 2) ≤ 2 * H + 2 := hrow
  have hcoef : (0:ℝ) < (6 : ℝ) - 1 := by norm_num
  have hsq : ((6 : ℝ) - 1) ^ 2 * (4 - H ^ 2) ≤ (2 * H + 2) ^ 2 := by
    have h1 : ((6 : ℝ) - 1) * Real.sqrt (4 - H ^ 2) * (((6 : ℝ) - 1) * Real.sqrt (4 - H ^ 2))
        ≤ (2 * H + 2) * (2 * H + 2) :=
      mul_le_mul hmul hmul (by nlinarith [hgnn, hcoef]) (by linarith)
    have he : ((6 : ℝ) - 1) * Real.sqrt (4 - H ^ 2) * (((6 : ℝ) - 1) * Real.sqrt (4 - H ^ 2))
        = ((6 : ℝ) - 1) ^ 2 * (4 - H ^ 2) := by
      nlinarith [hg2]
    linarith [he ▸ h1]
  have hquad : 0 ≤ 29 * H ^ 2 + 8 * H - 96 := by nlinarith
  have hkey : 20 * √7 ≤ 29 * H + 4 := by
    have h1 : 0 ≤ 20 * √7 := by positivity
    have h2 : 0 ≤ 29 * H + 4 := by linarith
    calc 20 * √7 = Real.sqrt ((20 * √7) ^ 2) := (Real.sqrt_sq h1).symm
      _ ≤ Real.sqrt ((29 * H + 4) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hsrad])
      _ = 29 * H + 4 := Real.sqrt_sq h2
  rw [show side = H + 2 from by linarith]
  linarith

theorem cirindom_6_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 6 (Circle 1) (Domino s))} (54 / 29 + 20 * √7 / 29) := by
  refine ⟨?_, cirindom_6_lower_bound⟩
  have hrad : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hrad0 : (0:ℝ) ≤ √7 := Real.sqrt_nonneg 7
  have hH0 : 0 ≤ (20 * √7 - 4) / 29 := by nlinarith
  have hG1 : 1 ≤ (8 * √7 + 10) / 29 := by nlinarith
  have hkey : ((8 * √7 + 10) / 29) ^ 2 + ((20 * √7 - 4) / 29) ^ 2 = 4 := by nlinarith [hrad]
  have hspan : ((6 : ℝ) - 1) * ((8 * √7 + 10) / 29) = 2 * ((20 * √7 - 4) / 29) + 2 := by ring
  have hval : (54 / 29 + 20 * √7 / 29) = ((20 * √7 - 4) / 29) + 2 := by ring
  rw [hval]
  exact cirindom_arrangement (by norm_num : 1 ≤ 6) hH0 hG1 hkey hspan

end SquarePacking
