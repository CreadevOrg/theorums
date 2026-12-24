# Seven axis-parallel squares need side 4 + 2/√3

This thread is **not submittable**: the site's statement quantifies over all packings, and the
theorem here assumes every square is a translate of the standard one. It is the first half of
route A for `squintri/7` (see `docs/prd-squintri-7.md`) and exists to be built on.

## The argument

`docs/proof-row-bound.md` has the full proof. In one paragraph: at any height, the squares
meeting the horizontal line have disjoint unit horizontal intervals inside a cross-section of
width `w(Y) = s - 2Y/√3`, so their number is at most `⌊w(Y)⌋`. Anchoring unit windows at the
base, the seven squares are counted by the windows `t = 0, 1, 2, ...`, and if `s < 4 + 2/√3`
then window `t` holds at most `4 - 2t/√3` squares, i.e. `3, 2, 1, 0, ...`, summing to 6. But
the windows partition the seven squares, so the sum is 7. Contradiction.

The value is attained by the record packing: rows of 4, 2 and 1 at bottom edges 0, 1, 2, which
needs the triangle to be 4 wide at height 1.

## State: proved in Lean

`Proof.lean` compiles with no `sorry` and no errors. The theorem is

```
theorem squintri_7_row_bound (s : ℝ) (q : Packing 7 (Square 1) (RegularPolygon 3 s))
    (hpar : ∀ i, ∃ v : R2, q.embeddings i = shift v) : 4 + 2 / √3 ≤ s
```

The pieces:

* `mem_shift_square`: a translated unit square is the open rectangle at `v`.
* `mem_cross`: inside the triangle at abscissa `p 0`, `|p 1| < (2r + p 0)/√3`.
* `ymem_cross`: a square whose left edge is at or left of `X` has its vertical interval inside
  the cross-section at `X` (the closed version, by a limiting argument).
* `count_le`: the counting lemma. Squares of one window have disjoint unit vertical intervals
  inside the cross-section, so the window holds at most as many squares as its length.
* `left_bound`, `right_bound`: the left edge of a square is at least `-2r` and its right edge at
  most `r - 1`, both by the limiting argument again.
* `squintri_7_row_bound`: four windows with capacities `3, 2, 1, 0`, covering all seven squares
  because `r < 5/3`, so `7 ≤ Σ |W t| ≤ 6`.

Not judged: the statement is not the site's, so `judge_lean` does not apply. The file is checked
by `lake env lean` alone.

## What it does not do

It says nothing about turned squares, and it cannot: `squintri/3` turns squares by 15° and beats
the row value. At `n = 7` the record itself is rotation-free, so the remaining problem is exactly
"turning a square cannot beat `4 + 2/√3` at `n = 7`".
