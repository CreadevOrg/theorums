# PRD: seven unit squares in an equilateral triangle

Status: open. This document is the plan; `threads/packing-arena/` holds the artifacts. Read this
first in any new session, then `AGENTS.md`.

## The case

| | |
|---|---|
| family | `squintri` |
| piece | `square` of side 1 |
| container | `triangle`, i.e. `RegularPolygon 3 s`: an **equilateral** triangle of side `s` |
| n | 7 |
| record | `4+2/sqrt(3)` = 5.154700538379252 |
| record proved by | Hiroaki Hosono, October 2026, computer-assisted |
| Lean credits | all null: no proof of anything for this case exists in Lean |

The container is not a right isosceles triangle. `packing_verify/lean.py` maps the family's
`triangle` container to `RegularPolygon 3 s`, the intersection of three half-planes at distance
`r = s / (2 tan(π/3)) = s / (2√3)` from the origin with outward normals at 0, 2π/3 and 4π/3. In
those coordinates the triangle has a vertical side at `x = r` on the right and its apex at
`(-2r, 0)`. The side is `s = 2√3 r`, the height is `3r`.

The record value is what it is because at height 1 above the base the triangle's width is exactly
`4`: `s - 2/√3 = 4`. Four squares sit in that row touching both slanted sides, two in the next
row, one above.

## Where the work stands

| piece | state |
|---|---|
| arrangement (`Nonempty (Packing 7 (Square 1) (RegularPolygon 3 (4+2/√3)))`) | **done**, judged accepted by all six checkers, `threads/packing-arena/squintri-7-arrangement/` |
| lower bound at the record value | **not started**, and not obviously reachable |
| lower bound below the record value | **in progress**, `threads/packing-arena/squintri-7-lower-bound/` |

## Why the lower bound is hard

Friedman's page credits Hosono; MinMax Arena describes the same work as a computer-assisted
proof whose Python checkers they replayed. There is no paper argument to port, and nothing in
Lean. So the record value cannot be reached by transcribing a proof: it has to be reconstructed
or machine-checked from scratch.

## Options

### A. Reconstruct a human argument at n = 7

Prove that any seven unit squares in the triangle of side `s` force `s ≥ 4 + 2/√3`.

* Why it might work: 7 is small. A structural claim ("some square sits in the bottom row", "at
  most one square can straddle a given line", a partition of the triangle into three corner
  regions and a middle band) plus a finite case analysis may close it. Rotations are the risk:
  the published argument allows them, and Hosono's method was computational, which suggests the
  case analysis on orientations is not small.
* Cost: unknown, likely weeks. Risk: high that it ends in "no such argument found".
* Payoff: `optimality` credit, and the first Lean proof for the family.

### B. Formalise a computer-assisted proof

Interval arithmetic over a finite combinatorial skeleton: which sides of the triangle each
square can touch, in which order along each side, with the squares' positions parameterised and
the resulting constraints discharged by branch and bound inside Lean.

* Why it might work: it is the shape of what Hosono did, so a proof exists to be rediscovered.
* Cost: high. Needs a formal interval arithmetic layer, a reflection or `decide`-based
  exhaustion, and careful bounds on the number of cases.
* Payoff: same as A.

### C. A rigorous bound below the record value

Prove `sqrt(28/√3) ∈ lowerBounds {s | Nonempty (Packing 7 (Square 1) (RegularPolygon 3 s))}`,
i.e. the area bound `n ≤ (√3/4) s²` at `n = 7`, which gives `s ≥ 4.0207`. Weaker than the record
by a wide margin, so it will not earn the `optimality` credit, and the site may record it as
nothing new. It is worth doing because:

1. It needs the measure of the container `RegularPolygon 3 s`, which every option needs and
   which does not exist in Lean today.
2. It is the first `lower_bound` artifact in this repository, so the pipeline (statement,
   proof, judge, deposit with `kind = "lower_bound"`) gets exercised end to end on a case with
   no risk of burning a real opportunity.
3. It is a real theorem: nobody has proved anything about this family in Lean.

* Cost: days, not weeks. Risk: low.
* Payoff: `lower_bound` credit at best; the measure lemma is the durable asset.

## Findings (2026-12-24)

**The record packing is rotation-free.** Every record in the family carries coordinates, and the
`turn` field says how far a square is turned. `squintri/7` is one of the few records with no turn
at all: its placements are centres `(1/2 + √3/3, 1/2)`, `(3/2 + √3/3, 1/2)`, ... `(2 + √3/3, 5/2)`,
the 4-2-1 rows, axis-parallel. At height 1 the triangle is exactly 4 wide, so the bottom row
touches both slanted sides, which is where `4 + 2/√3` comes from.

**Rotations do help in this family, just not at n = 7.** `squintri/3` needs 15° turns
(`turn: 2-√3`) and its record `3/2 + √3 = 3.232` is below the best stacked-row value `2 + 4/√3 =
3.309`. So no general "rotations never help" lemma is available, and the proof at n = 7 has to
rule rotations out by an argument specific to seven squares.

**The stacked-row value equals the record exactly at n = 7.** Minimising `max_j (k_j + 2(j+1)/√3)`
over compositions of 7 gives `4 + 2/√3`, uniquely at `4+2+1`. The same computation matches the
record at n = 1, 2, 4, 5, 7, 11, 16, 22, 29 and falls short of it elsewhere, which is the same
statement as the previous paragraph: the cases where the record needs rotations are exactly the
cases where the rows are not enough.

So route A splits cleanly:

* **A1, the row bound.** For axis-parallel packings, seven squares force `s ≥ 4 + 2/√3`.
  **Proved**, see `docs/proof-row-bound.md`: no compaction is needed, only that at any height the
  squares meeting the line have disjoint unit horizontal intervals, and that the counts in
  successive unit windows, `3, 2, 1, 0, ...`, sum to 6. Not submittable on its own, because the
  statement allows rotations. Formalisation is half done in
  `threads/packing-arena/squintri-7-row-bound/`: `count_le`, the measure argument that a window
  holds at most as many squares as the cross-section is long, compiles, and what remains is the
  two edge bounds, the four windows with capacities 3, 2, 1, 0, and the final `7 ≤ 6`.
* **A2, rotations at n = 7.** Show that turning a square cannot beat `4 + 2/√3`. This is the crux
  and the part Hosono's method presumably settled by search.

**Counting at each height is not enough.** The necessary condition "at height `Y` at most
`s - 2Y/√3` squares" allows about 8.6 squares-worth of capacity at `s = 4 + 2/√3`, far more than
7, so no argument that only counts intersections with horizontal lines can reach the record. A1
has to use that the squares in a row are side by side and reach the same top height.

## Decision

Do **C** now, in the open, and keep A as research. The measure of the triangle is the shared
dependency, so C is not a detour: it is the first milestone of A and B either way.

## Plan for C

The statement the site wants:

```lean
theorem squintri_7_lower_bound :
    √(28 / √3) ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 7 (Square 1) (RegularPolygon 3 s))}
```

Generated by `python3 -m packing_verify.lean squintri 7 lower_bound --value "sqrt(28/sqrt(3))"`.

### M1. The area of the container

`volume (RegularPolygon 3 s) = ENNReal.ofReal (3 * √3 * r ^ 2)` with `r = s / (2 * √3)`, which is
`ENNReal.ofReal (√3 / 4 * s ^ 2)`.

Route, with the pieces that already exist in this repository:

1. `mem_poly_iff` (proved in the arrangement thread): the polygon is the intersection of the
   three half-planes `x < r`, `-x/2 + y√3/2 < r`, `-x/2 - y√3/2 < r`.
2. `Tan 1` in `Definitions.lean` is exactly `{p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}`, the
   standard triangle. Its area is `1/2`: `volume_tan_one` in the taninsqu thread, proved by
   halving the unit square along the diagonal, with `volume_line` for the diagonal.
3. The linear map `L(x, y) = (3r(x + y), √3 r (x - y))` sends the standard triangle onto the
   polygon translated by `(-2r, 0)`, whose vertices are `(-2r, 0)`, `(r, ±√3 r)`. Then
   `|det L| = 6√3 r²`, and `MeasureTheory.Measure.addHaar_image_linearMap` gives the scaling.
   `volume_image` (isometries) handles the translation.
4. So `volume P = 6√3 r² · 1/2 = 3√3 r²`.

Remaining work: the set equality in step 3, which is `mem_poly_iff` rewritten through `L`, and
the determinant computation. Both are `linarith`/`field_simp` plus `Matrix.det_fin_two`.

### M2. The area inequality for packings

Generalise `area_le` from the taninsqu thread: for `q : Packing n (Square 1) (RegularPolygon 3 s)`,
`ENNReal.ofReal n ≤ volume (RegularPolygon 3 s)`. The pieces: the images are pairwise disjoint,
measurable (isometric images of a measurable set), and inside the container, so the measure of
the union is the sum and is at most the measure of the container. `volume_square` gives 1 per
square.

### M3. Arithmetic and statement

`n = 7`, so `7 ≤ √3/4 s²`, i.e. `s ≥ √(28/√3) = 4.0207...`. Note `√3/4 s² = 3√3 r²` with
`r = s/(2√3)`; keep the proof in `r` and only rewrite to `s` at the end.

### M4. Deposit

`kind = "lower_bound"`, `bound = "sqrt(28/sqrt(3))"` (the site's parser accepts it; `4.0207`
works too and is exact as a rational). Certificate from the certify workflow, same as taninsqu.

## Acceptance

* `python3 -m tools.theorums lint` clean, `check` clean with `PACKING_ARENA_CHECKER` set.
* `judge_lean.py squintri 7 lower_bound Proof.lean` returns `accepted: true` with all six
  checkers, paranoid mode.
* The deposit is accepted by `python3 -m packing_verify <contribution.json>` before sending.

## Environment

* Checker and judge: `/workspace/checker` (base commit `b7dd06b`), `lake comparator`,
  `python3 tools/judge_lean.py squintri 7 lower_bound <proof> --no-sandbox --mathlib /workspace/checker/lean`.
* Lean toolchain `leanprover/lean4:v4.37.1`, Mathlib from the checker's `lake-manifest.json`.
* Python: stdlib only in `tools/`, no PyYAML.
* The site's own statement generator and validator are the source of truth. Never hand-write a
  statement: generate it, and keep the generated file in the thread.

## Risks

* **Rotations.** The statement allows arbitrary isometries, so row arguments do not apply
  directly. This is why A is research and why the area bound (rotation-free) is the safe first
  target.
* **The measure of the polygon** may need more Mathlib plumbing than expected (`WithLp`
  bookkeeping, `LinearMap.det` for `Fin 2 → ℝ`). Timebox M1; if it stalls, the fallback is to
  bound the container by a rectangle (area `s × s√3/2`) for a weaker but trivial bound.
* **The site may treat a below-record bound as nothing new.** That is acceptable for this
  milestone; the measure lemma is the point.

## Log

* 2026-12-23: arrangement proved and judged; PRD written; C started.
* 2026-12-24: C proved and judged. `volume_polygon` closes through
  `EuclideanSpace.basisFun (Fin 2) ℝ` and `LinearMap.det_toMatrix`, so M1 is done and the
  measure of the container is available to A and B.
