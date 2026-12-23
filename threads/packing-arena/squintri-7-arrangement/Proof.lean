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

@[expose] public section

open Set

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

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

noncomputable def shift (v : ℝ²) : ℝ² ≃ᵢ ℝ² := IsometryEquiv.addRight v

/-- R, the distance from the centre of the triangle of side `4 + 2 / √3` to a side. -/
noncomputable def R : ℝ := (4 + 2 / √3) / (2 * Real.tan (Real.pi / 3))

theorem R_eq : R = (1 + 2 * √3) / 3 := by
  have hs : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  unfold R
  rw [Real.tan_pi_div_three]
  field_simp
  nlinarith

theorem cos_two_pi_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

theorem sin_two_pi_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

theorem cos_four_pi_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem sin_four_pi_three : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

/-- The three sides of the equilateral triangle, as three half-planes. -/
theorem mem_poly_iff (side : ℝ) (p : ℝ²) :
    p ∈ RegularPolygon 3 side ↔
      p 0 < side / (2 * Real.tan (Real.pi / 3)) ∧
      -(p 0 / 2) + p 1 * (√3 / 2) < side / (2 * Real.tan (Real.pi / 3)) ∧
      -(p 0 / 2) - p 1 * (√3 / 2) < side / (2 * Real.tan (Real.pi / 3)) := by
  have hc1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0
    · have h1 := h 1
      have e : p 0 * Real.cos (2 * Real.pi / 3) + p 1 * Real.sin (2 * Real.pi / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        simpa [hc1] using h1
      rw [cos_two_pi_three, sin_two_pi_three] at e
      linarith
    · have h2 := h 2
      have e : p 0 * Real.cos (2 * Real.pi * 2 / 3) + p 1 * Real.sin (2 * Real.pi * 2 / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        simpa [hc2] using h2
      rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_four_pi_three,
        sin_four_pi_three] at e
      linarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · simpa using h0
    · have e : p 0 * Real.cos (2 * Real.pi / 3) + p 1 * Real.sin (2 * Real.pi / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        rw [cos_two_pi_three, sin_two_pi_three]
        linarith
      simpa [hc1] using e
    · have e : p 0 * Real.cos (2 * Real.pi * 2 / 3) + p 1 * Real.sin (2 * Real.pi * 2 / 3)
          < side / (2 * Real.tan (Real.pi / 3)) := by
        rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_four_pi_three,
          sin_four_pi_three]
        linarith
      simpa [hc2] using e

/-- The unit square placed by the translation `t`. -/
theorem mem_shift_square (t p : ℝ²) :
    p ∈ shift t '' Square 1 ↔
      0 < p 0 - t 0 ∧ p 0 - t 0 < 1 ∧ 0 < p 1 - t 1 ∧ p 1 - t 1 < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Square, Set.mem_ofPred_eq] at hx
    simp only [shift, IsometryEquiv.addRight_apply, PiLp.add_apply]
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1],
      by linarith [hx.2.2.2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨!₂[p 0 - t 0, p 1 - t 1], ?_, ?_⟩
    · simp only [Square, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨h1, h2, h3, h4⟩
    · ext i
      fin_cases i <;> simp [shift]

/-- Four squares against the right side of the triangle, two in the next column, one in
the last: the rows of 4, 2 and 1 of the published construction, turned a quarter turn. -/
noncomputable def place (i : Fin 7) : ℝ² :=
  match i.val with
  | 0 => !₂[R - 1, -2]
  | 1 => !₂[R - 1, -1]
  | 2 => !₂[R - 1, 0]
  | 3 => !₂[R - 1, 1]
  | 4 => !₂[R - 2, -1]
  | 5 => !₂[R - 2, 0]
  | 6 => !₂[R - 3, -(1 / 2)]
  | _ => 0

theorem squintri_7_arrangement :
    Nonempty (Packing 7 (Square 1) (RegularPolygon 3 (4 + 2 / √3))) := by
  have hR : (4 + 2 / √3) / (2 * Real.tan (Real.pi / 3)) = (1 + 2 * √3) / 3 := R_eq
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨fun i => shift (place i), ?_, ?_⟩⟩
  · intro i j hij
    rw [disjoint_left]
    intro p hp hq
    rw [mem_shift_square] at hp hq
    fin_cases i <;> fin_cases j <;>
      simp only [place, R_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hp hq ⊢ <;>
      first
        | exact absurd rfl hij
        | (obtain ⟨a1, a2, a3, a4⟩ := hp
           obtain ⟨b1, b2, b3, b4⟩ := hq
           linarith)
  · intro i p hp
    rw [mem_shift_square] at hp
    rw [mem_poly_iff, hR]
    obtain ⟨h1, h2, h3', h4⟩ := hp
    refine ⟨?_, ?_, ?_⟩ <;>
      (fin_cases i <;>
        simp only [place, R_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3' h4 ⊢ <;>
        nlinarith [h3, h3p])

end SquarePacking
