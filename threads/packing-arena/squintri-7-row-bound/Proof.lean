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

Eight tans fill the square of side 2: its four unit cells, each cut along a diagonal.
A tan has area 1/2, so eight of them have area 4, the area of the square of side 2;
no smaller square holds them.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

open scoped NNReal ENNReal

local notation "R2" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

set_option maxHeartbeats 2000000

def Square (side : ℝ) : Set R2 :=
  {p : R2 | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

def Tan (leg : ℝ) : Set R2 :=
  {p : R2 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < leg}

def RegularPolygon (k : ℕ) (side : ℝ) : Set R2 :=
  {p : R2 | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

structure Packing (n : ℕ) (s : Set R2) (S : Set R2) where
  embeddings : Fin n → (R2 ≃ᵢ R2)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

theorem measurableSet_square (s : ℝ) : MeasurableSet (Square s) := by
  have h0 : Measurable fun p : R2 => p 0 := by fun_prop
  have h1 : Measurable fun p : R2 => p 1 := by fun_prop
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_lt h0 measurable_const).inter
    ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const)))

theorem measurableSet_tan (l : ℝ) : MeasurableSet (Tan l) := by
  have h0 : Measurable fun p : R2 => p 0 := by fun_prop
  have h1 : Measurable fun p : R2 => p 1 := by fun_prop
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_lt measurable_const h1).inter
    (measurableSet_lt (h0.add h1) measurable_const))

theorem volume_square (s : ℝ) : volume (Square s) = ENNReal.ofReal s * ENNReal.ofReal s := by
  have h : Square s = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 2 => Ioo 0 s) := by
    ext p
    simp only [Square, mem_ofPred_eq, mem_preimage, mem_pi, mem_univ, true_imp_iff,
      Fin.forall_fin_two, mem_Ioo]
    tauto
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp [Finset.prod_const, sq]

theorem volume_image (f : R2 ≃ᵢ R2) (S : Set R2) : volume (f '' S) = volume S := by
  have hmp : MeasurePreserving f.symm volume volume := by
    have h := IsometryEquiv.measurePreserving_euclideanHausdorffMeasure f.symm 2
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2] at h
  rw [show f '' S = f.symm ⁻¹' S from f.toEquiv.image_eq_preimage_symm S]
  exact hmp.measure_preimage_emb f.symm.toHomeomorph.measurableEmbedding S

theorem measurableSet_image (f : R2 ≃ᵢ R2) {S : Set R2} (h : MeasurableSet S) :
    MeasurableSet (f '' S) :=
  f.toHomeomorph.measurableEmbedding.measurableSet_image.2 h

def sumForm : R2 →ₗ[ℝ] ℝ where
  toFun p := p 0 + p 1
  map_add' := by intro x y; simp only [PiLp.add_apply]; ring
  map_smul' := by
    intro a x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem sumForm_apply (p : R2) : sumForm p = p 0 + p 1 := rfl

theorem volume_line (c : ℝ) : volume {p : R2 | p 0 + p 1 = c} = 0 := by
  set A : AffineSubspace ℝ R2 :=
    AffineSubspace.mk' (k := ℝ) (!₂[c, 0] : R2) (LinearMap.ker sumForm) with hA
  have hne : A ≠ ⊤ := by
    intro htop
    have hmem : (!₂[c + 1, 0] : R2) ∈ (A : Set R2) := by
      rw [htop]
      trivial
    simp only [hA, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker] at hmem
    rw [sumForm_apply] at hmem
    simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    linarith
  have hzero : volume (A : Set R2) = 0 := Measure.addHaar_affineSubspace volume A hne
  refine measure_mono_null ?_ hzero
  intro p hp
  simp only [mem_ofPred_eq] at hp
  simp only [hA, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  rw [sumForm_apply]
  simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

noncomputable def shift (v : R2) : R2 ≃ᵢ R2 := IsometryEquiv.addRight v

noncomputable def flip (c : R2) : R2 ≃ᵢ R2 :=
  (IsometryEquiv.neg R2).trans (IsometryEquiv.addRight c)

theorem shift_apply (v p : R2) : shift v p = p + v := IsometryEquiv.addRight_apply v p

theorem flip_apply (c p : R2) : flip c p = c - p := by
  rw [flip, IsometryEquiv.trans_apply, IsometryEquiv.neg_apply, IsometryEquiv.addRight_apply]
  abel

theorem mem_shift (v p : R2) :
    p ∈ shift v '' Tan 1 ↔ 0 < p 0 - v 0 ∧ 0 < p 1 - v 1 ∧ p 0 - v 0 + (p 1 - v 1) < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Tan, mem_ofPred_eq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only [shift_apply, PiLp.add_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p - v, ?_, ?_⟩
    · simp only [Tan, mem_ofPred_eq, PiLp.sub_apply]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [shift_apply]
      abel

theorem mem_flip (c p : R2) :
    p ∈ flip c '' Tan 1 ↔ 0 < c 0 - p 0 ∧ 0 < c 1 - p 1 ∧ (c 0 - p 0) + (c 1 - p 1) < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Tan, mem_ofPred_eq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only [flip_apply, PiLp.sub_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨c - p, ?_, ?_⟩
    · simp only [Tan, mem_ofPred_eq, PiLp.sub_apply]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [flip_apply]
      abel

def diag : Set R2 :=
  {p : R2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧ p 0 + p 1 = 1}

theorem volume_diag : volume diag = 0 := by
  refine measure_mono_null ?_ (volume_line 1)
  intro p hp
  simp only [diag, mem_ofPred_eq] at hp ⊢
  exact hp.2.2.2.2

theorem volume_tan_one : volume (Tan 1) = ENNReal.ofReal (1 / 2) := by
  have hmem : ∀ p : R2, p ∈ flip !₂[1, 1] '' Tan 1 ↔
      0 < 1 - p 0 ∧ 0 < 1 - p 1 ∧ (1 - p 0) + (1 - p 1) < 1 := by
    intro p
    rw [mem_flip]
    simp
  have himage : flip !₂[1, 1] '' Tan 1 =
      {p : R2 | 0 < 1 - p 0 ∧ 0 < 1 - p 1 ∧ (1 - p 0) + (1 - p 1) < 1} := by
    ext p
    exact hmem p
  have hsquare : Square 1 = Tan 1 ∪ flip !₂[1, 1] '' Tan 1 ∪ diag := by
    rw [himage]
    ext p
    simp only [Square, Tan, diag, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_trichotomy (p 0 + p 1) 1 with h | h | h
      · exact Or.inl (Or.inl ⟨h1, h3, h⟩)
      · exact Or.inr ⟨h1, h2, h3, h4, h⟩
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · rintro ((⟨h1, h3, h⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3, h4, h⟩)
      · exact ⟨h1, by linarith, h3, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact ⟨h1, h2, h3, h4⟩
  have hsub : Tan 1 ∪ flip !₂[1, 1] '' Tan 1 ⊆ Square 1 := by
    rw [hsquare]
    exact subset_union_left
  have hd : volume (Tan 1 ∪ flip !₂[1, 1] '' Tan 1) = volume (Square 1) := by
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (Square 1) = volume (Tan 1 ∪ flip !₂[1, 1] '' Tan 1 ∪ diag) := by rw [hsquare]
      _ ≤ volume (Tan 1 ∪ flip !₂[1, 1] '' Tan 1) + volume diag := measure_union_le _ _
      _ = volume (Tan 1 ∪ flip !₂[1, 1] '' Tan 1) := by rw [volume_diag, add_zero]
  have hdisj : Disjoint (Tan 1) (flip !₂[1, 1] '' Tan 1) := by
    rw [disjoint_left]
    intro p hp hq
    rw [hmem] at hq
    simp only [Tan, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨k1, k2, k3⟩ := hq
    linarith
  have hdouble : volume (Tan 1 ∪ flip !₂[1, 1] '' Tan 1) = volume (Tan 1) * 2 := by
    rw [measure_union hdisj (measurableSet_image _ (measurableSet_tan 1)), volume_image]
    ring
  have htwo : volume (Tan 1) * 2 = 1 := by
    rw [← hdouble, hd, volume_square]
    norm_num
  have hle : volume (Tan 1) ≤ volume (Square 1) := measure_mono (by
    rw [hsquare]
    exact subset_union_left.trans subset_union_left)
  rw [volume_square] at hle
  have hne : volume (Tan 1) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hreal : (volume (Tan 1)).toReal = 1 / 2 := by
    have h := congrArg ENNReal.toReal htwo
    simp only [ENNReal.toReal_mul, ENNReal.toReal_one] at h
    norm_num at h
    linarith
  rw [← ENNReal.ofReal_toReal hne, hreal]

/-- The polygon is the three half-planes of its sides, at distance `r = s / (2√3)`. -/
theorem mem_poly_iff (side : ℝ) (p : R2) :
    p ∈ RegularPolygon 3 side ↔
      p 0 < side / (2 * Real.tan (Real.pi / 3)) ∧
      -(p 0 / 2) + p 1 * (√3 / 2) < side / (2 * Real.tan (Real.pi / 3)) ∧
      -(p 0 / 2) - p 1 * (√3 / 2) < side / (2 * Real.tan (Real.pi / 3)) := by
  have hc1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
  have c2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have s2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have s4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0
    · have h1 := h 1
      have e : p 0 * Real.cos (2 * Real.pi / 3) + p 1 * Real.sin (2 * Real.pi / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        simpa [hc1] using h1
      rw [c2, s2] at e
      linarith
    · have h2 := h 2
      have e : p 0 * Real.cos (2 * Real.pi * 2 / 3) + p 1 * Real.sin (2 * Real.pi * 2 / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        simpa [hc2] using h2
      rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, c4, s4] at e
      linarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · simpa using h0
    · have e : p 0 * Real.cos (2 * Real.pi / 3) + p 1 * Real.sin (2 * Real.pi / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        rw [c2, s2]; linarith
      simpa [hc1] using e
    · have e : p 0 * Real.cos (2 * Real.pi * 2 / 3) + p 1 * Real.sin (2 * Real.pi * 2 / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, c4, s4]; linarith
      simpa [hc2] using e

/-- A translated unit square is the open rectangle of side 1 at `v`. -/
theorem mem_shift_square (v p : R2) :
    p ∈ shift v '' Square 1 ↔
      v 0 < p 0 ∧ p 0 < v 0 + 1 ∧ v 1 < p 1 ∧ p 1 < v 1 + 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Square, mem_ofPred_eq] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [shift_apply, PiLp.add_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨p - v, ?_, ?_⟩
    · simp only [Square, mem_ofPred_eq, PiLp.sub_apply]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [shift_apply]
      abel

/-- Inside the triangle, at abscissa `p 0` the vertical extent is `2 * (2r + p 0) / √3`. -/
theorem mem_cross {s : ℝ} {p : R2} (hp : p ∈ RegularPolygon 3 s) :
    |p 1| < (2 * (s / (2 * Real.tan (Real.pi / 3))) + p 0) / √3 := by
  rw [mem_poly_iff] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  set r : ℝ := s / (2 * Real.tan (Real.pi / 3)) with hr
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have key1 : p 1 * √3 < 2 * r + p 0 := by nlinarith [h1]
  have key2 : -(p 1 * √3) < 2 * r + p 0 := by nlinarith [h2]
  rw [abs_lt]
  constructor
  · rw [← neg_div, div_lt_iff₀ h3p]
    nlinarith [key2]
  · rw [lt_div_iff₀ h3p]
    nlinarith [key1]

/-- A square whose left edge is at or left of `X` has its vertical interval inside the
cross-section of the triangle at `X`, in the closed sense. -/
theorem ymem_cross {s X y : ℝ} {v : R2}
    (hx : v 0 ≤ X)
    (h : ∀ p : R2, p ∈ shift v '' Square 1 → p ∈ RegularPolygon 3 s)
    (hy : y ∈ Set.Ioo (v 1) (v 1 + 1)) :
    |y| ≤ (2 * (s / (2 * Real.tan (Real.pi / 3))) + X) / √3 := by
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have key : ∀ d : ℝ, 0 < d → d < 1 →
      |y| * √3 < 2 * (s / (2 * Real.tan (Real.pi / 3))) + v 0 + d := by
    intro d hd0 hd1
    have hmem : (!₂[v 0 + d, y] : R2) ∈ RegularPolygon 3 s := by
      refine h _ ?_
      rw [mem_shift_square]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      exact ⟨by linarith, by linarith, hy.1, hy.2⟩
    have hc := mem_cross hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have := (lt_div_iff₀ h3p).1 hc
    linarith [this]
  rw [le_div_iff₀ h3p]
  by_contra hcon
  push_neg at hcon
  set gap : ℝ := |y| * √3 - 2 * (s / (2 * Real.tan (Real.pi / 3))) - X with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  have hd : 0 < min gap 1 / 2 := by positivity
  have hd1 : min gap 1 / 2 < 1 := by
    have : min gap 1 ≤ 1 := min_le_right _ _
    linarith
  have := key (min gap 1 / 2) hd hd1
  have hmin : min gap 1 ≤ gap := min_le_left _ _
  rw [hgap] at hmin
  linarith

/-- At a vertical line, the squares of one window have disjoint unit vertical intervals inside
the cross-section, so there are at most as many as its length. -/
theorem count_le {n : ℕ} {s X : ℝ} (q : Packing n (Square 1) (RegularPolygon 3 s))
    (v : Fin n → R2) (hv : ∀ i, q.embeddings i = shift (v i))
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, X - 1 < v i 0 ∧ v i 0 ≤ X)
    (hne : I.Nonempty) :
    (I.card : ℝ) ≤ (4 * (s / (2 * Real.tan (Real.pi / 3))) + 2 * X) / √3 := by
  set r : ℝ := s / (2 * Real.tan (Real.pi / 3)) with hr
  set c : ℝ := (2 * r + X) / √3 with hc
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hsub : ∀ i ∈ I, Set.Ioo (v i 1) (v i 1 + 1) ⊆ Set.Icc (-c) c := by
    intro i hi y hy
    have hle := ymem_cross (s := s) (X := X) (v := v i) (hI i hi).2
      (fun p hp => q.inside i (by rw [hv i]; exact hp)) hy
    exact ⟨by rw [hc]; linarith [neg_abs_le y], by rw [hc]; linarith [le_abs_self y]⟩
  have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (Set.Ioo (v i 1) (v i 1 + 1)) (Set.Ioo (v j 1) (v j 1 + 1)) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    set x : ℝ := (min (v i 0) (v j 0) + 1 + max (v i 0) (v j 0)) / 2 with hx
    have hli : min (v i 0) (v j 0) ≤ v i 0 := min_le_left _ _
    have hlj : min (v i 0) (v j 0) ≤ v j 0 := min_le_right _ _
    have hhi : v i 0 ≤ max (v i 0) (v j 0) := le_max_left _ _
    have hhj : v j 0 ≤ max (v i 0) (v j 0) := le_max_right _ _
    have hspan : max (v i 0) (v j 0) - min (v i 0) (v j 0) < 1 := by
      rcases le_total (v i 0) (v j 0) with h | h
      · rw [min_eq_left h, max_eq_right h]; linarith [(hI i hi).1, (hI j hj).2]
      · rw [min_eq_right h, max_eq_left h]; linarith [(hI j hj).1, (hI i hi).2]
    have h1 : (!₂[x, y] : R2) ∈ q.embeddings i '' Square 1 := by
      rw [hv i, mem_shift_square]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      exact ⟨by rw [hx]; linarith, by rw [hx]; linarith, hyi.1, hyi.2⟩
    have h2 : (!₂[x, y] : R2) ∈ q.embeddings j '' Square 1 := by
      rw [hv j, mem_shift_square]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      exact ⟨by rw [hx]; linarith, by rw [hx]; linarith, hyj.1, hyj.2⟩
    exact Set.disjoint_left.1 (q.disjoint hij) h1 h2
  have hvol : volume (⋃ i ∈ I, Set.Ioo (v i 1) (v i 1 + 1))
      = ∑ i ∈ I, volume (Set.Ioo (v i 1) (v i 1 + 1)) :=
    measure_biUnion_finset hdisj fun i _ => measurableSet_Ioo
  have hle : volume (⋃ i ∈ I, Set.Ioo (v i 1) (v i 1 + 1)) ≤ volume (Set.Icc (-c) c) :=
    measure_mono (Set.iUnion₂_subset hsub)
  rw [hvol] at hle
  simp only [Real.volume_Ioo, Real.volume_Icc] at hle
  have hsum : (∑ i ∈ I, ENNReal.ofReal ((v i 1 + 1) - v i 1)) = (I.card : ENNReal) := by
    simp
  rw [hsum] at hle
  have hc0 : 0 < c := by
    obtain ⟨i, hi⟩ := hne
    have h1 := hsub i hi (show v i 1 + 1 / 4 ∈ Set.Ioo (v i 1) (v i 1 + 1) from
      ⟨by linarith, by linarith⟩)
    have h2 := hsub i hi (show v i 1 + 3 / 4 ∈ Set.Ioo (v i 1) (v i 1 + 1) from
      ⟨by linarith, by linarith⟩)
    linarith [h1.1, h2.2]
  have hfin : (I.card : ℝ) ≤ c + c := by
    have hle' : ENNReal.ofReal (I.card : ℝ) ≤ ENNReal.ofReal (c + c) := by simpa using hle
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hc0])).1 hle'
  have hcc : c + c = (4 * r + 2 * X) / √3 := by
    rw [hc]; field_simp
    ring
  linarith

/-- Left edge of every square is at or right of the apex line `x = -2r`. -/
theorem left_bound {n : ℕ} {s : ℝ} (q : Packing n (Square 1) (RegularPolygon 3 s))
    (v : Fin n → R2) (hv : ∀ i, q.embeddings i = shift (v i)) (i : Fin n) :
    -2 * (s / (2 * Real.tan (Real.pi / 3))) ≤ v i 0 := by
  set r : ℝ := s / (2 * Real.tan (Real.pi / 3)) with hr
  have key : ∀ d : ℝ, 0 < d → d < 1 → -2 * r < v i 0 + d := by
    intro d hd0 hd1
    have hmem : (!₂[v i 0 + d, v i 1 + 1 / 2] : R2) ∈ RegularPolygon 3 s := by
      refine q.inside i ?_
      rw [hv i, mem_shift_square]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [mem_poly_iff, ← hr] at hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp] at hmem
    obtain ⟨-, h1, h2⟩ := hmem
    nlinarith [h1, h2]
  by_contra hcon
  push_neg at hcon
  set d : ℝ := min (1 / 2) ((-2 * r - v i 0) / 2) with hd
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (by norm_num) (by linarith)
  have hd1 : d < 1 := by
    rw [hd]
    have : min (1 / 2) ((-2 * r - v i 0) / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  have hkey := key d hd0 hd1
  have hmin : d ≤ (-2 * r - v i 0) / 2 := by
    rw [hd]
    exact min_le_right _ _
  linarith

/-- Right edge of every square is at or left of `x = r - 1`. -/
theorem right_bound {n : ℕ} {s : ℝ} (q : Packing n (Square 1) (RegularPolygon 3 s))
    (v : Fin n → R2) (hv : ∀ i, q.embeddings i = shift (v i)) (i : Fin n) :
    v i 0 ≤ s / (2 * Real.tan (Real.pi / 3)) - 1 := by
  set r : ℝ := s / (2 * Real.tan (Real.pi / 3)) with hr
  have key : ∀ d : ℝ, 0 < d → d < 1 → v i 0 + d < r := by
    intro d hd0 hd1
    have hmem : (!₂[v i 0 + d, v i 1 + 1 / 2] : R2) ∈ RegularPolygon 3 s := by
      refine q.inside i ?_
      rw [hv i, mem_shift_square]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [mem_poly_iff, ← hr] at hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp] at hmem
    exact hmem.1
  by_contra hcon
  push_neg at hcon
  rcases le_total r (v i 0) with hge | hlt
  · have hkey := key (1 / 2) (by norm_num) (by norm_num)
    linarith
  · have hd0 : 0 < (r - v i 0 + 1) / 2 := by linarith
    have hd1 : (r - v i 0 + 1) / 2 < 1 := by linarith
    have hkey := key _ hd0 hd1
    linarith

/-- Seven axis-parallel unit squares need side at least `4 + 2/√3`. -/
theorem squintri_7_row_bound (s : ℝ) (q : Packing 7 (Square 1) (RegularPolygon 3 s))
    (hpar : ∀ i, ∃ v : R2, q.embeddings i = shift v) :
    4 + 2 / √3 ≤ s := by
  by_contra hlt
  push_neg at hlt
  choose v hv using hpar
  set r : ℝ := s / (2 * Real.tan (Real.pi / 3)) with hr
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htan : Real.tan (Real.pi / 3) = √3 := Real.tan_pi_div_three
  have hs : s = 2 * √3 * r := by
    rw [hr, htan]
    field_simp
  have hrlt : r < 5 / 3 := by
    rw [hs] at hlt
    have h2 : (2 * √3 * r) * √3 < (4 + 2 / √3) * √3 :=
      mul_lt_mul_of_pos_right hlt h3p
    have e1 : (4 + 2 / √3) * √3 = 4 * √3 + 2 := by
      field_simp
    have e2 : (2 * √3 * r) * √3 = 6 * r := by
      nlinarith [h3]
    rw [e1, e2] at h2
    have h4 : √3 < 2 := by nlinarith [h3, h3p]
    nlinarith [h2, h4]
  have hleft : ∀ i, -2 * r ≤ v i 0 := fun i => by
    rw [hr]; exact left_bound q v hv i
  have hright : ∀ i, v i 0 ≤ r - 1 := fun i => by
    rw [hr]; exact right_bound q v hv i
  set X : ℕ → ℝ := fun t => r - t - 1 with hX
  set W : ℕ → Finset (Fin 7) :=
    fun t => Finset.univ.filter (fun i => X t - 1 < v i 0 ∧ v i 0 ≤ X t) with hW
  have hmemW : ∀ (t : ℕ) (i : Fin 7), i ∈ W t ↔ X t - 1 < v i 0 ∧ v i 0 ≤ X t := by
    intro t i
    simp [hW]
  have wgen : ∀ (t : ℕ) (i : Fin 7),
      i ∈ W t ↔ r - (t + 2) < v i 0 ∧ v i 0 ≤ r - (t + 1) := by
    intro t i
    have hXt : X t = r - (t + 1) := by
      simp only [hX]
      push_cast
      ring
    rw [hmemW, hXt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  have hcover' : ∀ i : Fin 7, i ∈ W 0 ∨ i ∈ W 1 ∨ i ∈ W 2 ∨ i ∈ W 3 := by
    intro i
    have ha : r - 5 < v i 0 := by linarith [hleft i, hrlt]
    have hb : v i 0 ≤ r - 1 := hright i
    rcases lt_or_ge (r - 4) (v i 0) with h | h
    · rcases lt_or_ge (r - 3) (v i 0) with h' | h'
      · rcases lt_or_ge (r - 2) (v i 0) with h'' | h''
        · exact Or.inl ((wgen 0 i).2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
        · exact Or.inr (Or.inl ((wgen 1 i).2 ⟨by push_cast; linarith, by push_cast; linarith⟩))
      · exact Or.inr (Or.inr (Or.inl
          ((wgen 2 i).2 ⟨by push_cast; linarith, by push_cast; linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr
        ((wgen 3 i).2 ⟨by push_cast; linarith, by push_cast; linarith⟩)))
  have hcover : (Finset.univ : Finset (Fin 7)) ⊆ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := by
    intro i _
    rcases hcover' i with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  have hcard : (Finset.univ : Finset (Fin 7)).card ≤ (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card :=
    Finset.card_le_card hcover
  have hunion : (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card
      ≤ (W 0).card + (W 1).card + (W 2).card + (W 3).card := by
    have a := Finset.card_union_le (W 0 ∪ W 1 ∪ W 2) (W 3)
    have b := Finset.card_union_le (W 0 ∪ W 1) (W 2)
    have c := Finset.card_union_le (W 0) (W 1)
    omega
  have cap : ∀ t : ℕ, t ≤ 3 → (W t).card ≤ 3 - t := by
    intro t ht
    by_cases hemp : W t = ∅
    · rw [hemp]
      exact Nat.zero_le _
    · have hne : (W t).Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
      have hI : ∀ i ∈ W t, X t - 1 < v i 0 ∧ v i 0 ≤ X t := fun i hi => (hmemW t i).1 hi
      have hc := count_le q v hv (W t) hI hne
      have hreal : ((W t).card : ℝ) * √3 < 4 * √3 - 2 * (t : ℝ) := by
        have hc' : ((W t).card : ℝ) * √3 ≤ 4 * r + 2 * (r - (t : ℝ) - 1) := by
          have hm := mul_le_mul_of_nonneg_right hc (le_of_lt h3p)
          rwa [div_mul_cancel₀ _ (ne_of_gt h3p)] at hm
        have hs3 : 6 * r < 4 * √3 + 2 := by
          have h2 := mul_lt_mul_of_pos_right hlt h3p
          rw [hs] at h2
          have e : (4 + 2 / √3) * √3 = 4 * √3 + 2 := by field_simp
          rw [e] at h2
          nlinarith [h2, h3]
        nlinarith [hc', hs3]
      have h4 : √3 < 2 := by nlinarith [h3, h3p]
      have hstep : ((W t).card : ℝ) < 4 - (t : ℝ) := by
        rcases t with _ | _ | _ | _ | t
        · have h := hreal
          norm_num at h
          have h' : ((W 0).card : ℝ) < 4 := by exact_mod_cast h
          have e : (4 : ℝ) - ((0 : ℕ) : ℝ) = 4 := by norm_num
          linarith
        · have h1 : ((W 1).card : ℝ) * √3 < 4 * √3 - 2 := by
            have h := hreal; norm_num at h; exact h
          have hle : 4 * √3 - 2 ≤ 3 * √3 := by nlinarith [h4]
          have h2 := lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hle) (le_of_lt h3p)
          have e : (4 : ℝ) - ((1 : ℕ) : ℝ) = 3 := by norm_num
          linarith
        · have h1 : ((W 2).card : ℝ) * √3 < 4 * √3 - 4 := by
            have h := hreal; norm_num at h; exact h
          have hle : 4 * √3 - 4 ≤ 2 * √3 := by nlinarith [h4]
          have h2 := lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hle) (le_of_lt h3p)
          have e : (4 : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
          linarith
        · have h1 : ((W 3).card : ℝ) * √3 < 4 * √3 - 6 := by
            have h := hreal; norm_num at h; exact h
          have hle : 4 * √3 - 6 ≤ 1 * √3 := by nlinarith [h4]
          have h2 := lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hle) (le_of_lt h3p)
          have e : (4 : ℝ) - ((3 : ℕ) : ℝ) = 1 := by norm_num
          linarith
        · omega
      have hnat : (W t).card < 4 - t := by
        have hc4 : ((W t).card : ℝ) < ((4 - t : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : t ≤ 4)]
          push_cast
          linarith [hstep]
        exact_mod_cast hc4
      omega
  have hsum : (W 0).card + (W 1).card + (W 2).card + (W 3).card ≤ 6 := by
    have c0 := cap 0 (by norm_num)
    have c1 := cap 1 (by norm_num)
    have c2 := cap 2 (by norm_num)
    have c3 := cap 3 le_rfl
    omega
  have huniv : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  omega

end SquarePacking
