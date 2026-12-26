import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 800000

noncomputable section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/-! ### The shapes -/

def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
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

/-! ### Two coordinates in an interval -/

/-- Two numbers of `[0, L]` on the same side of `L / 2` are at most `L / 2` apart. -/
lemma half_close {L p q : ℝ} (hL : 0 ≤ L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ L) (hq0 : 0 ≤ q) (hq1 : q ≤ L)
    (h : p ≤ L / 2 ↔ q ≤ L / 2) : |p - q| ≤ L / 2 := by
  by_cases hle : p ≤ L / 2
  · have hle' : q ≤ L / 2 := h.mp hle
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · push Not at hle
    have hq : L / 2 < q := by
      by_contra hc
      push Not at hc
      exact absurd (h.mpr hc) (not_le.mpr hle)
    rw [abs_sub_le_iff]
    constructor <;> linarith

/-- Two squares: `a ^ 2 ≤ M ^ 2` from `|a| ≤ M`. -/
lemma sq_le_sq_of_abs_le {a M : ℝ} (hM : 0 ≤ M) (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg hM]
  exact h

/-- The quadrant of a point: `0`, `1` below and `2`, `3` above the middle line. -/
noncomputable def quad (L : ℝ) (p : ℝ²) : Fin 4 :=
  if p 0 ≤ L / 2 then (if p 1 ≤ L / 2 then 0 else 1) else (if p 1 ≤ L / 2 then 2 else 3)

/-- Two points of the same quadrant are on the same side of both middle lines. -/
lemma quad_iff {L : ℝ} {p q : ℝ²} (h : quad L p = quad L q) :
    (p 0 ≤ L / 2 ↔ q 0 ≤ L / 2) ∧ (p 1 ≤ L / 2 ↔ q 1 ≤ L / 2) := by
  unfold quad at h
  by_cases h1 : p 0 ≤ L / 2 <;> by_cases h2 : p 1 ≤ L / 2 <;>
    by_cases h3 : q 0 ≤ L / 2 <;> by_cases h4 : q 1 ≤ L / 2 <;>
    simp only [h1, h2, h3, h4, if_true, if_false] at h
  all_goals first
    | exact absurd h (by decide)
    | exact ⟨iff_of_true h1 h3, iff_of_true h2 h4⟩
    | exact ⟨iff_of_true h1 h3, iff_of_false h2 h4⟩
    | exact ⟨iff_of_false h1 h3, iff_of_true h2 h4⟩
    | exact ⟨iff_of_false h1 h3, iff_of_false h2 h4⟩

/-! ### The lower bounds -/

/-- Two unit circles in a square need side at least `2 + √2`. -/
theorem cirinsqu_2_lower {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (h : Nonempty (Packing n (Circle 1) (Square s))) : 2 + Real.sqrt 2 ≤ s := by
  obtain ⟨P⟩ := h
  obtain ⟨hcoin, hsep⟩ := centres_of_packing P
  have hn0 : 0 < n := by omega
  set c := P.embeddings with hc
  have hL : 0 ≤ s - 2 := by
    have := hcoin ⟨0, hn0⟩
    linarith [this.1, this.2.1]
  -- one from each side: the centres live in a square of side `s - 2`
  have hmem : ∀ i : Fin n, 0 ≤ c i 0 0 - 1 ∧ c i 0 0 - 1 ≤ s - 2 ∧
      0 ≤ c i 0 1 - 1 ∧ c i 0 1 - 1 ≤ s - 2 := by
    intro i
    have := hcoin i
    exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2.1],
      by linarith [this.2.2.2]⟩
  have hsep2 : 2 ≤ dist (c ⟨0, hn0⟩ 0) (c ⟨1, by omega⟩ 0) := hsep _ _ (by simp)
  have hi := hmem ⟨0, hn0⟩
  have hj := hmem ⟨1, by omega⟩
  have hΔ0 : |c ⟨0, hn0⟩ 0 0 - c ⟨1, by omega⟩ 0 0| ≤ s - 2 := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hi.1, hi.2.1, hj.1, hj.2.1]
  have hΔ1 : |c ⟨0, hn0⟩ 0 1 - c ⟨1, by omega⟩ 0 1| ≤ s - 2 := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hi.2.2.1, hi.2.2.2, hj.2.2.1, hj.2.2.2]
  have hsq : dist (c ⟨0, hn0⟩ 0) (c ⟨1, by omega⟩ 0) ^ 2 ≤ 2 * (s - 2) ^ 2 := by
    rw [dist_sq_eq]
    have h0 := sq_le_sq_of_abs_le hL hΔ0
    have h1 := sq_le_sq_of_abs_le hL hΔ1
    linarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnnd : (0:ℝ) ≤ dist (c ⟨0, hn0⟩ 0) (c ⟨1, by omega⟩ 0) := dist_nonneg
  nlinarith [hsep2, hsq, hnnd, h2, h2pos, hL]

/-- Five unit circles in a square need side at least `2 + 2√2`. -/
theorem cirinsqu_5_lower {n : ℕ} (hn : 5 ≤ n) {s : ℝ}
    (h : Nonempty (Packing n (Circle 1) (Square s))) : 2 + 2 * Real.sqrt 2 ≤ s := by
  obtain ⟨P⟩ := h
  obtain ⟨hcoin, hsep⟩ := centres_of_packing P
  have hn0 : 0 < n := by omega
  set c := P.embeddings with hc
  have hL : 0 ≤ s - 2 := by
    have := hcoin ⟨0, hn0⟩
    linarith [this.1, this.2.1]
  have hmem : ∀ i : Fin n, 0 ≤ c i 0 0 - 1 ∧ c i 0 0 - 1 ≤ s - 2 ∧
      0 ≤ c i 0 1 - 1 ∧ c i 0 1 - 1 ≤ s - 2 := by
    intro i
    have := hcoin i
    exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2.1],
      by linarith [this.2.2.2]⟩
  -- the five first centres fall in four quadrants of the inner square
  have hcard : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by
    simp [Fintype.card_fin]
  set emb : Fin 5 → Fin n := fun k => ⟨k, by omega⟩ with hemb
  have hinj : Function.Injective emb := by
    intro a b hab
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin 5 => quad (s - 2) (pt (c (emb k) 0 0 - 1) (c (emb k) 0 1 - 1))) hcard
  obtain ⟨hb1eq, hb2eq⟩ := quad_iff hbij
  have hsep5 : 2 ≤ dist (c (emb i) 0) (c (emb j) 0) :=
    hsep _ _ (fun hEq => hij (hinj hEq))
  have hΔ0 : |c (emb i) 0 0 - c (emb j) 0 0| ≤ (s - 2) / 2 := by
    have hi := hmem (emb i)
    have hj := hmem (emb j)
    have hiff : (c (emb i) 0 0 - 1 ≤ (s - 2) / 2) ↔ (c (emb j) 0 0 - 1 ≤ (s - 2) / 2) := by
      simpa using hb1eq
    have := half_close (p := c (emb i) 0 0 - 1) (q := c (emb j) 0 0 - 1) hL
      hi.1 hi.2.1 hj.1 hj.2.1 hiff
    simpa using this
  have hΔ1 : |c (emb i) 0 1 - c (emb j) 0 1| ≤ (s - 2) / 2 := by
    have hi := hmem (emb i)
    have hj := hmem (emb j)
    have hiff : (c (emb i) 0 1 - 1 ≤ (s - 2) / 2) ↔ (c (emb j) 0 1 - 1 ≤ (s - 2) / 2) := by
      simpa using hb2eq
    have := half_close (p := c (emb i) 0 1 - 1) (q := c (emb j) 0 1 - 1) hL
      hi.2.2.1 hi.2.2.2 hj.2.2.1 hj.2.2.2 hiff
    simpa using this
  have hhalf : (0:ℝ) ≤ (s - 2) / 2 := by linarith
  have h0 := sq_le_sq_of_abs_le hhalf hΔ0
  have h1 := sq_le_sq_of_abs_le hhalf hΔ1
  have hd : dist (c (emb i) 0) (c (emb j) 0) ^ 2 ≤ (s - 2) ^ 2 / 2 := by
    rw [dist_sq_eq]; nlinarith [h0, h1]
  have h4 : (4 : ℝ) ≤ (s - 2) ^ 2 / 2 := by
    have hnnd : (0:ℝ) ≤ dist (c (emb i) 0) (c (emb j) 0) := dist_nonneg
    nlinarith [hsep5, hd, hnnd]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [h4, hL, h2, h2pos, Real.sqrt_nonneg 2]

/-! ### The arrangements -/

/-- The two centres, at opposite corners of a square of side `√2`. -/
def pair2 : Fin 2 → ℝ² := ![pt 1 1, pt (1 + Real.sqrt 2) (1 + Real.sqrt 2)]

/-- The five centres: four corners and the middle of a square of side `2√2`. -/
def five5 : Fin 5 → ℝ² :=
  ![pt 1 1, pt (1 + 2 * Real.sqrt 2) 1, pt 1 (1 + 2 * Real.sqrt 2),
    pt (1 + 2 * Real.sqrt 2) (1 + 2 * Real.sqrt 2), pt (1 + Real.sqrt 2) (1 + Real.sqrt 2)]

theorem cirinsqu_2_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 2 (Circle 1) (Square s))} (2 + Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · refine packing_of_centres pair2 ?_ ?_
    · intro i
      fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pair2] <;> try linarith
    · intro i j hij
      have hsq : 4 ≤ dist (pair2 i) (pair2 j) ^ 2 := by
        rw [dist_sq_eq]
        fin_cases i <;> fin_cases j <;>
          simp [pair2, pt_zero, pt_one] <;>
          first
            | (exfalso; exact hij rfl)
            | (field_simp; nlinarith [h2, h2pos])
      have hnn : (0:ℝ) ≤ dist (pair2 i) (pair2 j) := dist_nonneg
      nlinarith [hsq, hnn]
  · intro s hs
    exact cirinsqu_2_lower (by norm_num) hs

theorem cirinsqu_5_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 5 (Circle 1) (Square s))} (2 + 2 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · refine packing_of_centres five5 ?_ ?_
    · intro i
      fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [five5] <;> try linarith
    · intro i j hij
      have hsq : 4 ≤ dist (five5 i) (five5 j) ^ 2 := by
        rw [dist_sq_eq]
        fin_cases i <;> fin_cases j <;>
          simp [five5, pt_zero, pt_one] <;>
          first
            | (exfalso; exact hij rfl)
            | (field_simp; nlinarith [h2, h2pos])
      have hnn : (0:ℝ) ≤ dist (five5 i) (five5 j) := dist_nonneg
      nlinarith [hsq, hnn]
  · intro s hs
    exact cirinsqu_5_lower (by norm_num) hs

end SquarePacking
