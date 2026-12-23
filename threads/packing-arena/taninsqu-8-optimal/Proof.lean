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

theorem area_le {n : ℕ} {s : ℝ} (q : Packing n (Tan 1) (Square s)) :
    (n : ENNReal) * volume (Tan 1) ≤ volume (Square s) := by
  calc (n : ENNReal) * volume (Tan 1)
      = ∑ i : Fin n, volume (q.embeddings i '' Tan 1) := by
        simp [volume_image]
    _ = volume (⋃ i, q.embeddings i '' Tan 1) := by
        rw [measure_iUnion (fun i j h => q.disjoint h)
          fun i => measurableSet_image _ (measurableSet_tan 1), tsum_fintype]
    _ ≤ volume (Square s) := measure_mono (iUnion_subset q.inside)

noncomputable def emb (i : Fin 8) : R2 ≃ᵢ R2 :=
  match i.val with
  | 0 => shift !₂[0, 0]
  | 1 => flip !₂[1, 1]
  | 2 => shift !₂[1, 0]
  | 3 => flip !₂[2, 1]
  | 4 => shift !₂[0, 1]
  | 5 => flip !₂[1, 2]
  | 6 => shift !₂[1, 1]
  | 7 => flip !₂[2, 2]
  | _ => shift 0

theorem emb_disjoint : Pairwise fun i j : Fin 8 => Disjoint (emb i '' Tan 1) (emb j '' Tan 1) := by
  intro i j hij
  rw [disjoint_left]
  intro p hp hq
  fin_cases i <;> fin_cases j <;>
    simp only [emb, mem_shift, mem_flip, Matrix.cons_val_zero, Matrix.cons_val_one] at hp hq ⊢ <;>
    first
      | exact absurd rfl hij
      | (obtain ⟨a1, a2, a3⟩ := hp
         obtain ⟨b1, b2, b3⟩ := hq
         linarith)

theorem emb_inside : ∀ i : Fin 8, emb i '' Tan 1 ⊆ Square 2 := by
  intro i p hp
  fin_cases i <;>
    simp only [emb, mem_shift, mem_flip, Matrix.cons_val_zero, Matrix.cons_val_one, Square,
      mem_ofPred_eq] at hp ⊢ <;>
    (obtain ⟨a1, a2, a3⟩ := hp) <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem taninsqu_8_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 8 (Tan 1) (Square s))} 2 := by
  constructor
  · exact ⟨⟨emb, emb_disjoint, emb_inside⟩⟩
  · rintro s ⟨q⟩
    have hpos : 0 < s := by
      have hmem : q.embeddings 0 !₂[1/4, 1/4] ∈ Square s := by
        refine q.inside 0 (mem_image_of_mem _ ?_)
        simp only [Tan, mem_ofPred_eq]
        constructor
        · norm_num
        constructor
        · norm_num
        · norm_num
      simp only [Square, mem_ofPred_eq] at hmem
      linarith [hmem.1]
    have hh : (4 : ℝ) ≤ s * s := by
      have h := area_le q
      rw [volume_tan_one, volume_square] at h
      have key : ENNReal.ofReal (4 : ℝ) = (8 : ENNReal) * ENNReal.ofReal (1 / 2) := by
        rw [show (8 : ENNReal) = ENNReal.ofReal (8 : ℝ) by simp]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
      have h4 : ENNReal.ofReal (4 : ℝ) ≤ ENNReal.ofReal s * ENNReal.ofReal s := by
        rw [key]
        exact h
      have hmul : ENNReal.ofReal (s * s) = ENNReal.ofReal s * ENNReal.ofReal s :=
        ENNReal.ofReal_mul (le_of_lt hpos)
      rw [← hmul] at h4
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
    nlinarith

end SquarePacking
