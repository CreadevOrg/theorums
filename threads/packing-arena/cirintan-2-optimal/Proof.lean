/-
Two unit circles in a tan of leg s need s at least 2 + 2*sqrt(2).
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

def Tan (leg : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < leg}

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

lemma norm_single_pair (a : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) a‖ = |a| * √2 := by
  have h0 : (EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) a) 0 = a := by
    simp
  have h1 : (EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single (1 : Fin 2) a) 1 = a := by
    simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show a ^ 2 + a ^ 2 = (|a| * √2) ^ 2 from by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring]
  exact Real.sqrt_sq (by positivity)

/-- containment forces the centre of the disk to be far enough from each side -/
lemma contain_ineqs {s : ℝ} {φ : ℝ² ≃ᵢ ℝ²} (h : φ '' Circle 1 ⊆ Tan s) :
    1 ≤ (φ 0) 0 ∧ 1 ≤ (φ 0) 1 ∧ (φ 0) 0 + (φ 0) 1 + √2 ≤ s := by
  have hmem : ∀ q : ℝ², dist q (φ 0) < 1 → q ∈ Tan s := by
    intro q hq
    exact h (by rw [image_circle_one]; exact hq)
  have hc : (φ 0) ∈ Tan s := hmem _ (by simp)
  have hc0 : 0 < (φ 0) 0 := hc.1
  have hc1 : 0 < (φ 0) 1 := hc.2.1
  have hcs : (φ 0) 0 + (φ 0) 1 < s := hc.2.2
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (1 - (φ 0) 0) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (0 : Fin 2) (-(1 - ε))‖ = 1 - ε := by
      rw [norm_single, abs_neg, abs_of_pos (by linarith)]
    have hq : (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) ∈ Tan s := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      linarith
    have hval : (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) 0 = (φ 0) 0 + -(1 - ε) := by
      simp
    have h0 : 0 < (φ 0 + EuclideanSpace.single (0 : Fin 2) (-(1 - ε))) 0 := hq.1
    rw [hval] at h0
    linarith
  · by_contra hlt
    push_neg at hlt
    set ε : ℝ := (1 - (φ 0) 1) / 2 with hεdef
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hε1 : ε < 1 := by rw [hεdef]; linarith
    have hn : ‖EuclideanSpace.single (1 : Fin 2) (-(1 - ε))‖ = 1 - ε := by
      rw [norm_single, abs_neg, abs_of_pos (by linarith)]
    have hq : (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) ∈ Tan s := by
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, hn]
      linarith
    have hval : (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) 1 = (φ 0) 1 + -(1 - ε) := by
      simp
    have h1 : 0 < (φ 0 + EuclideanSpace.single (1 : Fin 2) (-(1 - ε))) 1 := hq.2.1
    rw [hval] at h1
    linarith
  · by_contra hlt
    push_neg at hlt
    set t : ℝ := (s - (φ 0) 0 - (φ 0) 1 + √2) / 4 with htdef
    have ht0 : 0 < t := by rw [htdef]; linarith
    have ht2 : t < √2 / 2 := by rw [htdef]; linarith
    have ht1 : t * √2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hq : (φ 0 + EuclideanSpace.single (0 : Fin 2) t +
        EuclideanSpace.single (1 : Fin 2) t) ∈ Tan s := by
      apply hmem
      rw [dist_eq_norm]
      have hsub : φ 0 + EuclideanSpace.single (0 : Fin 2) t +
          EuclideanSpace.single (1 : Fin 2) t - φ 0 =
          EuclideanSpace.single (0 : Fin 2) t + EuclideanSpace.single (1 : Fin 2) t := by abel
      rw [hsub, norm_single_pair, abs_of_pos ht0]
      exact ht1
    have e0 : (φ 0 + EuclideanSpace.single (0 : Fin 2) t +
        EuclideanSpace.single (1 : Fin 2) t) 0 = (φ 0) 0 + t := by simp
    have e1 : (φ 0 + EuclideanSpace.single (0 : Fin 2) t +
        EuclideanSpace.single (1 : Fin 2) t) 1 = (φ 0) 1 + t := by simp
    have hsum : (φ 0 + EuclideanSpace.single (0 : Fin 2) t +
        EuclideanSpace.single (1 : Fin 2) t) 0 +
        (φ 0 + EuclideanSpace.single (0 : Fin 2) t +
        EuclideanSpace.single (1 : Fin 2) t) 1 < s := hq.2.2
    rw [e0, e1] at hsum
    linarith

/-- two disjoint unit disks have centres at distance at least two -/
lemma two_centres_apart {s : ℝ} (P : Packing 2 (Circle 1) (Tan s)) :
    2 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) := by
  by_contra h
  push_neg at h
  have hd : Disjoint ((P.embeddings 0) '' Circle 1) ((P.embeddings 1) '' Circle 1) :=
    P.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [image_circle_one, image_circle_one, disjoint_left] at hd
  have hhalf : ‖(2:ℝ)‖⁻¹ = 1 / 2 := by norm_num
  have hm0 : dist (midpoint ℝ (P.embeddings 0 0) (P.embeddings 1 0)) (P.embeddings 0 0) < 1 := by
    rw [dist_midpoint_left, hhalf]
    linarith
  have hm1 : dist (midpoint ℝ (P.embeddings 0 0) (P.embeddings 1 0)) (P.embeddings 1 0) < 1 := by
    rw [dist_midpoint_right, hhalf]
    linarith
  exact hd hm0 hm1

lemma dist_sq_eq (q c : ℝ²) :
    dist q c ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Real.sq_sqrt (by positivity)]

/-- the bound: two unit circles in a tan need leg at least `2 + 2√2` -/
theorem cirintan_2_lower_bound :
    (2 + 2 * √2) ∈ lowerBounds {s : ℝ | Nonempty (Packing 2 (Circle 1) (Tan s))} := by
  intro s hs
  rcases hs with ⟨P⟩
  obtain ⟨hx0, hy0, hh0⟩ := contain_ineqs (P.inside 0)
  obtain ⟨hx1, hy1, hh1⟩ := contain_ineqs (P.inside 1)
  have hd := two_centres_apart P
  have hsq : (0:ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : √2 * √2 = 2 := by
    rw [← pow_two]; exact Real.sq_sqrt (by norm_num)
  have hdx : |(P.embeddings 0 0) 0 - (P.embeddings 1 0) 0| ≤ s - √2 - 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdy : |(P.embeddings 0 0) 1 - (P.embeddings 1 0) 1| ≤ s - √2 - 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h4 : 4 ≤ dist (P.embeddings 0 0) (P.embeddings 1 0) ^ 2 := by
    nlinarith [hd]
  have hbound : dist (P.embeddings 0 0) (P.embeddings 1 0) ^ 2 ≤ 2 * (s - √2 - 2) ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [sq_abs ((P.embeddings 0 0) 0 - (P.embeddings 1 0) 0),
      sq_abs ((P.embeddings 0 0) 1 - (P.embeddings 1 0) 1)]
  have hL : 0 ≤ s - √2 - 2 := by
    have := abs_nonneg ((P.embeddings 0 0) 0 - (P.embeddings 1 0) 0)
    linarith
  nlinarith [h4, hbound, hL, hsq2, hsq]

lemma dist_eq_sqrt (q c : ℝ²) :
    dist q c = Real.sqrt ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

lemma coord_le_dist (q c : ℝ²) (j : Fin 2) : |q j - c j| ≤ dist q c := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p := 2) (x := q - c) (i := j)
  simpa [PiLp.sub_apply] using this

lemma sum_le (q c : ℝ²) :
    (q 0 - c 0) + (q 1 - c 1) ≤ √2 * dist q c := by
  have hsq : dist q c = Real.sqrt ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := dist_eq_sqrt q c
  rw [hsq]
  set a := q 0 - c 0 with ha
  set b := q 1 - c 1 with hb
  by_cases hneg : a + b ≤ 0
  · have : 0 ≤ √2 * Real.sqrt (a ^ 2 + b ^ 2) := by positivity
    linarith
  have h : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h0 : 0 ≤ a + b := le_of_lt (not_le.1 hneg)
  calc a + b = Real.sqrt ((a + b) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) := Real.sqrt_le_sqrt h
    _ = √2 * Real.sqrt (a ^ 2 + b ^ 2) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

/-- a disk of radius one about a centre inside the tan stays inside, and the leg it needs -/
lemma addLeft_subset {v : ℝ²} (hx1 : 1 ≤ v 0) (hy1 : 1 ≤ v 1) :
    (IsometryEquiv.addLeft v) '' Circle 1 ⊆ Tan (v 0 + v 1 + √2) := by
  have hsq : (0:ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  intro q hq
  rw [image_circle_one] at hq
  have hq' : dist q v < 1 := by simpa using hq
  have hx := coord_le_dist q v 0
  have hy := coord_le_dist q v 1
  have hs := sum_le q v
  rw [abs_le] at hx hy
  constructor
  · linarith [hx.2]
  constructor
  · linarith [hy.2]
  · nlinarith [hs, hq', hsq]

/-- the least leg is attained: two circles at `(1, 1+√2)` and `(1+√2, 1)` -/
theorem cirintan_2_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 2 (Circle 1) (Tan s))} (2 + 2 * √2) := by
  refine ⟨?_, cirintan_2_lower_bound⟩
  set v0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) (1 + √2) with hv0
  set v1 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 + √2) + EuclideanSpace.single (1 : Fin 2) 1 with hv1
  have hv00 : v0 0 = 1 := by simp [hv0]
  have hv01 : v0 1 = 1 + √2 := by simp [hv0]
  have hv10 : v1 0 = 1 + √2 := by simp [hv1]
  have hv11 : v1 1 = 1 := by simp [hv1]
  have hsum0 : v0 0 + v0 1 + √2 = 2 + 2 * √2 := by rw [hv00, hv01]; ring
  have hsum1 : v1 0 + v1 1 + √2 = 2 + 2 * √2 := by rw [hv10, hv11]; ring
  have hd : dist v0 v1 = 2 := by
    rw [dist_eq_sqrt, hv00, hv01, hv10, hv11]
    rw [show (1 - (1 + √2)) ^ 2 + (1 + √2 - 1) ^ 2 = 4 from by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    norm_num
  have hdisj : Disjoint ((IsometryEquiv.addLeft v0) '' Circle 1)
      ((IsometryEquiv.addLeft v1) '' Circle 1) := by
    rw [image_circle_one, image_circle_one, disjoint_left]
    intro q hq0 hq1
    have h0 : dist q v0 < 1 := by simpa using hq0
    have h1 : dist q v1 < 1 := by simpa using hq1
    have ht := dist_triangle v0 q v1
    rw [hd, dist_comm v0 q] at ht
    linarith
  refine ⟨{
    embeddings := fun i => if i = 0 then IsometryEquiv.addLeft v0 else IsometryEquiv.addLeft v1
    disjoint := ?_
    inside := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hdisj, disjoint_comm]
  · intro i
    fin_cases i
    · simpa [hsum0] using addLeft_subset (v := v0) (by simp [hv00]) (by simp [hv01])
    · simpa [hsum1] using addLeft_subset (v := v1) (by simp [hv10]) (by simp [hv11])

end SquarePacking

