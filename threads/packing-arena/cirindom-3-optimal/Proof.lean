/-
Three unit circles in a domino need a long side of 3/2 + sqrt(7)/2.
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

def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- A domino, the rectangle of sides `2 * side` and `side`, without its border. -/
def Domino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < side}

structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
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

/-- three reals pairwise at least `g` apart have two at least `2 * g` apart -/
lemma two_apart3 {a b c g : ℝ} (hab : g ≤ |a - b|) (hac : g ≤ |a - c|) (hbc : g ≤ |b - c|) :
    2 * g ≤ |a - b| ∨ 2 * g ≤ |a - c| ∨ 2 * g ≤ |b - c| := by
  have hba : g ≤ |b - a| := by rw [abs_sub_comm]; exact hab
  have hca : g ≤ |c - a| := by rw [abs_sub_comm]; exact hac
  have hcb : g ≤ |c - b| := by rw [abs_sub_comm]; exact hbc
  have key : ∀ p q r : ℝ, p ≤ q → q ≤ r → g ≤ |p - q| → g ≤ |q - r| → 2 * g ≤ |p - r| := by
    intro p q r hpq hqr h1 h2
    rw [abs_of_nonpos (by linarith : p - q ≤ 0)] at h1
    rw [abs_of_nonpos (by linarith : q - r ≤ 0)] at h2
    rw [abs_of_nonpos (by linarith : p - r ≤ 0)]
    linarith
  rcases le_total a b with hle_ab | hle_ba
  · rcases le_total b c with hle_bc | hle_cb
    · exact Or.inr (Or.inl (key a b c hle_ab hle_bc hab hbc))
    · rcases le_total a c with hle_ac | hle_ca
      · exact Or.inl (key a c b hle_ac hle_cb hac hcb)
      · refine Or.inr (Or.inr ?_)
        rw [abs_sub_comm]
        exact key c a b hle_ca hle_ab hca hab
  · rcases le_total c b with hle_cb | hle_bc
    · refine Or.inr (Or.inl ?_)
      rw [abs_sub_comm]
      exact key c b a hle_cb hle_ba hcb hba
    · rcases le_total a c with hle_ac | hle_ca
      · exact Or.inr (Or.inr (key b a c hle_ba hle_ac hba hac))
      · refine Or.inl ?_
        rw [abs_sub_comm]
        exact key b c a hle_bc hle_ca hbc hca

/-- the bound: three unit circles in a domino need a long side of `3/2 + √7/2` -/
theorem cirindom_3_lower_bound :
    (3 / 2 + √7 / 2) ∈ lowerBounds {s : ℝ | Nonempty (Packing 3 (Circle 1) (Domino s))} := by
  intro side hside
  obtain ⟨P⟩ := hside
  have b0 := domino_contain_ineqs (P.inside 0)
  have b1 := domino_contain_ineqs (P.inside 1)
  have b2 := domino_contain_ineqs (P.inside 2)
  have hsq7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7pos : (0:ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  -- the domino has height at least two
  have hside2 : 2 ≤ side := by linarith [b0.2.2.1, b0.2.2.2]
  by_cases hbig : 4 ≤ side
  · have h7le : √7 ≤ 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), Real.sqrt_nonneg 7]
    linarith
  have hH2 : side - 2 < 2 := by linarith
  have hH0 : 0 ≤ side - 2 := by linarith
  have hHnonneg : 0 ≤ 4 - (side - 2) ^ 2 := by nlinarith
  -- every pair of centres differs by at least √(4 - H²) in x
  have hgap : ∀ i j : Fin 3, i ≠ j →
      Real.sqrt (4 - (side - 2) ^ 2) ≤ |((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0| := by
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

  -- some pair differs by at least twice that
  -- every pair of x coordinates is at most `2 * side - 2` apart
  have hbnd : ∀ i j : Fin 3,
      |((P.embeddings i) 0) 0 - ((P.embeddings j) 0) 0| ≤ 2 * side - 2 := by
    intro i j
    have d0 := domino_contain_ineqs (P.inside i)
    have d1 := domino_contain_ineqs (P.inside j)
    rw [abs_le]
    constructor <;> linarith [d0.1, d0.2.1, d1.1, d1.2.1]
  have htwo : 2 * Real.sqrt (4 - (side - 2) ^ 2) ≤ 2 * side - 2 := by
    obtain h | h | h := two_apart3 (hgap 0 1 (by decide)) (hgap 0 2 (by decide))
      (hgap 1 2 (by decide))
    · linarith [hbnd 0 1]
    · linarith [hbnd 0 2]
    · linarith [hbnd 1 2]
  -- and the quadratic
  set H := side - 2 with hHdef
  have hH2' : H < 2 := hH2
  have hg0 : 0 ≤ Real.sqrt (4 - H ^ 2) := Real.sqrt_nonneg _
  have hgsq : Real.sqrt (4 - H ^ 2) ^ 2 = 4 - H ^ 2 := Real.sq_sqrt hHnonneg
  have hgle : Real.sqrt (4 - H ^ 2) ≤ H + 1 := by linarith
  have hsq : Real.sqrt (4 - H ^ 2) ^ 2 ≤ (H + 1) ^ 2 := by nlinarith
  have hquad : 0 ≤ 2 * H ^ 2 + 2 * H - 3 := by nlinarith
  have hkey : √7 ≤ 2 * H + 1 := by
    rw [show √7 = Real.sqrt 7 from rfl, ← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 2 * H + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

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

/-- the least long side is attained: three circles in one row, alternating heights -/
theorem cirindom_3_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 3 (Circle 1) (Domino s))} (3 / 2 + √7 / 2) := by
  refine ⟨?_, cirindom_3_lower_bound⟩
  set H : ℝ := (√7 - 1) / 2 with hHdef
  set G : ℝ := (√7 + 1) / 2 with hGdef
  have hsq7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hH0 : 0 ≤ H := by rw [hHdef]; nlinarith [Real.sqrt_nonneg 7]
  have hG1 : 1 ≤ G := by rw [hGdef]; nlinarith [Real.sqrt_nonneg 7]
  have hGH : G = H + 1 := by rw [hHdef, hGdef]; ring
  have hside : (3:ℝ) / 2 + √7 / 2 = H + 2 := by rw [hHdef]; ring
  have hkey : G ^ 2 + H ^ 2 = 4 := by rw [hHdef, hGdef]; nlinarith
  -- the three centres
  set c0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 with hc0
  set c1 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 + G) +
    EuclideanSpace.single (1 : Fin 2) (1 + H) with hc1
  set c2 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 + 2 * G) +
    EuclideanSpace.single (1 : Fin 2) 1 with hc2
  have e00 : c0 0 = 1 := by simp [hc0]
  have e01 : c0 1 = 1 := by simp [hc0]
  have e10 : c1 0 = 1 + G := by simp [hc1]
  have e11 : c1 1 = 1 + H := by simp [hc1]
  have e20 : c2 0 = 1 + 2 * G := by simp [hc2]
  have e21 : c2 1 = 1 := by simp [hc2]
  -- distances
  have d01 : dist c0 c1 = 2 := by
    rw [dist_eq_sqrt, e00, e01, e10, e11]
    have h : (1 - (1 + G)) ^ 2 + (1 - (1 + H)) ^ 2 = 4 := by nlinarith
    rw [h]; norm_num
  have d12 : dist c1 c2 = 2 := by
    rw [dist_eq_sqrt, e10, e11, e20, e21]
    have h : (1 + G - (1 + 2 * G)) ^ 2 + (1 + H - 1) ^ 2 = 4 := by nlinarith
    rw [h]; norm_num
  have d02 : 2 ≤ dist c0 c2 := by
    rw [dist_eq_sqrt, e00, e01, e20, e21]
    have h : (1 - (1 + 2 * G)) ^ 2 + (1 - 1) ^ 2 = (2 * G) ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * G)]
    linarith
  -- the centres as a family
  set c : Fin 3 → ℝ² := ![c0, c1, c2] with hcdef
  have hc0 : c 0 = c0 := by simp [hcdef]
  have hc1 : c 1 = c1 := by simp [hcdef]
  have hc2 : c 2 = c2 := by simp [hcdef]
  have p01 : 2 ≤ dist (c 0) (c 1) := by rw [hc0, hc1]; exact d01.ge
  have p10 : 2 ≤ dist (c 1) (c 0) := by rw [dist_comm]; exact p01
  have p02 : 2 ≤ dist (c 0) (c 2) := by rw [hc0, hc2]; exact d02
  have p20 : 2 ≤ dist (c 2) (c 0) := by rw [dist_comm]; exact p02
  have p12 : 2 ≤ dist (c 1) (c 2) := by rw [hc1, hc2]; exact d12.ge
  have p21 : 2 ≤ dist (c 2) (c 1) := by rw [dist_comm]; exact p12
  have hdist : ∀ i j : Fin 3, i ≠ j → 2 ≤ dist (c i) (c j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact p01 | exact p10 | exact p02 | exact p20 | exact p12 | exact p21
  have b0 : 1 ≤ (c 0) 0 ∧ (c 0) 0 ≤ 2 * (H + 2) - 1 ∧ 1 ≤ (c 0) 1 ∧ (c 0) 1 ≤ (H + 2) - 1 := by
    simp only [hc0, e00, e01]
    exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  have b1 : 1 ≤ (c 1) 0 ∧ (c 1) 0 ≤ 2 * (H + 2) - 1 ∧ 1 ≤ (c 1) 1 ∧ (c 1) 1 ≤ (H + 2) - 1 := by
    simp only [hc1, e10, e11]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have b2 : 1 ≤ (c 2) 0 ∧ (c 2) 0 ≤ 2 * (H + 2) - 1 ∧ 1 ≤ (c 2) 1 ∧ (c 2) 1 ≤ (H + 2) - 1 := by
    simp only [hc2, e20, e21]
    exact ⟨by linarith, by linarith, by norm_num, by linarith⟩
  have hbd : ∀ i : Fin 3, 1 ≤ (c i) 0 ∧ (c i) 0 ≤ 2 * (H + 2) - 1 ∧
      1 ≤ (c i) 1 ∧ (c i) 1 ≤ (H + 2) - 1 := by
    intro i
    fin_cases i <;> first | exact b0 | exact b1 | exact b2
  refine ⟨{
    embeddings := fun i => IsometryEquiv.addRight (c i)
    disjoint := fun i j hij => circle_images_disjoint (hdist i j hij)
    inside := fun i => by
      rw [hside]
      exact disk_in_domino (hbd i).1 (hbd i).2.1 (hbd i).2.2.1 (hbd i).2.2.2 }⟩

end SquarePacking
