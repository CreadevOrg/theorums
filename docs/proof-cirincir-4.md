# Four unit circles need a circle of radius 1 + √2

The value 1 + √2 = 2.41421… is on the record for `cirincir/4`, in the table of
[Erich Friedman's Packing Center](https://erich-friedman.github.io/packing/cirincir/), and nobody
had proved it. The lower bound on file was 2.30930…, from Kunda Shi. This proof reaches the value,
so the four circles at the corners of a square of side two are optimal.

## What a proof needs

Write `C` for the circle of radius `R`, and let `c₁ … c₄` be the centres of the four unit circles.
Two facts come from the record's definition:

- each circle lies inside `C`, and `C` is open, so `‖cᵢ‖ + 1 ≤ R`;
- the circles are disjoint, and each is open, so `‖cᵢ − cⱼ‖ ≥ 2`.

The classical route sorts the four centres by angle about the origin. Four angles sum to 2π, so two
consecutive ones are at most 90° apart, and two centres in a 90° wedge of radius `R − 1` are at most
`√2(R − 1)` apart. Sorting points by angle in Lean means a lot of `arg` machinery, and there is a
shorter way.

## Four vectors in the plane cannot be pairwise obtuse

**Lemma.** Among any four vectors of the plane, two have a non-negative dot product.

Suppose not, so all six dot products are negative. The first vector `w = v₀` is nonzero. Every dot
product can be read through `w`:

`⟪u, v⟫ · ‖w‖² = ⟪w, u⟫ · ⟪w, v⟫ + [w, u] · [w, v]`,

where `[u, v] = u₀v₁ − u₁v₀` is the determinant. That is the decomposition of `u` and `v` in the
basis `w, w⊥`, written out; it is an identity in six real numbers.

Take `u, v` from `{v₁, v₂, v₃}`. The left side is negative, and `⟪w, u⟫ · ⟪w, v⟫` is a product of
two negative numbers, so

`[w, u] · [w, v] < 0`.

Three numbers cannot have all three pairwise products negative: the product of the three products,
`[w,v₁][w,v₂] · [w,v₂][w,v₃] · [w,v₁][w,v₃]`, would be negative, but it equals
`([w,v₁][w,v₂][w,v₃])²`, a square. Contradiction.

## The bound

Take the pair with `⟪cᵢ, cⱼ⟫ ≥ 0`. Then

`‖cᵢ − cⱼ‖² = ‖cᵢ‖² + ‖cⱼ‖² − 2⟪cᵢ, cⱼ⟫ ≤ 2(R − 1)²`,

while `‖cᵢ − cⱼ‖² ≥ 4`. So `(R − 1)² ≥ 2`, and since `R ≥ 1`, `R ≥ 1 + √2`.

## The arrangement

Four unit circles centred at `(1,1), (−1,1), (−1,−1), (1,−1)`. Each centre is `√2` from the origin,
so each circle lies in the circle of radius `1 + √2`; any two centres differ by 2 in one coordinate,
so no two circles meet. Together with the bound this gives `R = 1 + √2` exactly.

## Where this stops

The same lemma gives `√2` for every `n ≥ 4`, and `√2` is the truth only at `n = 4`. Five circles
need `1 + 1/sin(π/5)` and six need `3`, and both come from the smallest angular gap between
consecutive centres, at most `2π/n`. That is the next proof, and it is the one that needs the
sorting this one avoided.

The Lean file is [`threads/packing-arena/cirincir-4-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirincir-4-optimal/Proof.lean).
