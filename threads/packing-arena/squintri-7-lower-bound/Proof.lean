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

/-- The linear map taking the standard triangle to the triangle of inradius `r`. -/
noncomputable def triMap (r : ℝ) : R2 →ₗ[ℝ] R2 where
  toFun p := !₂[3 * r * (p 0 + p 1), √3 * r * (p 0 - p 1)]
  map_add' := by intro a b; ext i <;> fin_cases i <;> simp <;> ring
  map_smul' := by intro c a; ext i <;> fin_cases i <;> simp <;> ring

/-- Its determinant: the area of the triangle is `6√3 r²` times the area of the standard one. -/
theorem det_triMap (r : ℝ) : LinearMap.det (triMap r) = -6 * √3 * r ^ 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  simp [triMap]
  ring

/-- The image of the standard triangle, moved left by `2r`, is the triangle of inradius `r`. -/
theorem image_triMap (r : ℝ) (hr : 0 < r) :
    shift !₂[-(2 * r), 0] '' (triMap r '' Tan 1) = RegularPolygon 3 (2 * √3 * r) := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hR : 2 * √3 * r / (2 * Real.tan (Real.pi / 3)) = r := by
    rw [Real.tan_pi_div_three]; field_simp
  ext q
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    rw [shift_apply]
    simp only [Tan, mem_ofPred_eq] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rw [mem_poly_iff, hR]
    simp [triMap]
    refine ⟨?_, ?_, ?_⟩
    · ring_nf
      nlinarith [mul_lt_mul_of_pos_left hp3 hr]
    · ring_nf
      rw [h3]
      nlinarith [hr, hp1, hp2, hp3]
    · ring_nf
      rw [h3]
      nlinarith [hr, hp1, hp2, hp3]
  · intro hq
    rw [mem_poly_iff, hR] at hq
    obtain ⟨h0, h1, h2⟩ := hq
    refine ⟨triMap r !₂[(q 0 + 2 * r + q 1 * √3) / (6 * r),
      (q 0 + 2 * r - q 1 * √3) / (6 * r)], ⟨_, ?_, rfl⟩, ?_⟩
    · rw [Tan]
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_, ?_⟩ <;> (field_simp; nlinarith [hr, h3, h3p])
    · rw [shift_apply]
      ext i
      fin_cases i <;> simp [triMap] <;> field_simp <;> nlinarith [h3, hr]

/-- The area of the triangle of side `s = 2√3 r`. -/
theorem volume_polygon (r : ℝ) (hr : 0 < r) :
    volume (RegularPolygon 3 (2 * √3 * r)) = ENNReal.ofReal (3 * √3 * r ^ 2) := by
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hpos : (0 : ℝ) < 6 * √3 * r ^ 2 := by positivity
  have habs : |LinearMap.det (triMap r)| = 6 * √3 * r ^ 2 := by
    rw [det_triMap, abs_of_neg (by linarith)]
    ring
  rw [← image_triMap r hr, volume_image, MeasureTheory.Measure.addHaar_image_linearMap,
    habs, volume_tan_one, ← ENNReal.ofReal_mul (le_of_lt hpos)]
  congr 1
  ring

theorem area_le {n : ℕ} {s : ℝ} (q : Packing n (Square 1) (RegularPolygon 3 s)) :
    (n : ENNReal) * volume (Square 1) ≤ volume (RegularPolygon 3 s) := by
  calc (n : ENNReal) * volume (Square 1)
      = ∑ i : Fin n, volume (q.embeddings i '' Square 1) := by simp [volume_image]
    _ = volume (⋃ i, q.embeddings i '' Square 1) := by
        rw [measure_iUnion (fun i j h => q.disjoint h)
          fun i => measurableSet_image _ (measurableSet_square 1), tsum_fintype]
    _ ≤ volume (RegularPolygon 3 s) := measure_mono (iUnion_subset q.inside)

/-- A triangle of side `s ≤ 0` is empty: summing the three half-plane inequalities gives
`0 < 3r ≤ 0`. -/
theorem polygon_empty_of_nonpos {s : ℝ} (hs : s ≤ 0) : RegularPolygon 3 s = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  rw [mem_poly_iff] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  have htan : 0 < Real.tan (Real.pi / 3) := by
    rw [Real.tan_pi_div_three]
    exact Real.sqrt_pos.2 (by norm_num)
  have hd : (0:ℝ) < 2 * Real.tan (Real.pi / 3) := by linarith
  have hr : s / (2 * Real.tan (Real.pi / 3)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hd.le
  linarith

theorem squintri_7_lower_bound :
    √(28 / √3) ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 7 (Square 1) (RegularPolygon 3 s))} := by
  rintro s ⟨q⟩
  have hs : 0 < s := by
    rcases lt_or_ge 0 s with hlt | hle
    · exact hlt
    · exfalso
      have hemp : RegularPolygon 3 s = ∅ := polygon_empty_of_nonpos hle
      have hsub : q.embeddings 0 '' Square 1 ⊆ (∅ : Set R2) := by
        rw [← hemp]; exact q.inside 0
      have hpt : (!₂[(1 : ℝ) / 2, 1 / 2] : R2) ∈ Square 1 := by
        simp [Square]
        norm_num
      have hne : (q.embeddings 0 '' Square 1).Nonempty := ⟨_, mem_image_of_mem _ hpt⟩
      rw [Set.subset_empty_iff] at hsub
      rw [hsub] at hne
      exact hne.ne_empty rfl
  set r : ℝ := s / (2 * √3) with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hside : 2 * √3 * r = s := by rw [hrdef]; field_simp
  have h := area_le q
  rw [← hside, volume_square, volume_polygon r hr] at h
  have h7 : (7 : ℝ) ≤ 3 * √3 * r ^ 2 := by
    have h' : ENNReal.ofReal (7 : ℝ) ≤ ENNReal.ofReal (3 * √3 * r ^ 2) := by
      simpa [ENNReal.ofReal_one, mul_one] using h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
  have hsq : 28 / √3 ≤ s ^ 2 := by
    have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = 12 * r ^ 2 := by
      rw [← hside]
      nlinarith [h3]
    rw [hs2, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
    nlinarith [h7]
  calc √(28 / √3) ≤ √(s ^ 2) := Real.sqrt_le_sqrt hsq
    _ = s := Real.sqrt_sq hs.le

end SquarePacking
