# The row bound: seven axis-parallel squares need side `4 + 2/√3`

This is the first half of route A for `squintri/7` (see `docs/prd-squintri-7.md`). It is proved
on paper here and not yet formalised. The second half, that turning a square cannot do better,
is open, and is the only gap left.

## Statement

Let `T` be the equilateral triangle `RegularPolygon 3 s`, of side `s` and height `s√3/2`, with its
base horizontal. Let seven unit squares lie inside `T`, pairwise disjoint, each with its sides
parallel to the axes. Then `s ≥ 4 + 2/√3`.

Nothing is assumed about the vertical position of the squares: they need not be sorted into
rows, and their `y` coordinates need not be integers. The argument does not compact them, which
is what makes it formalisable: no continuity or limit argument over a packing is needed.

## Two facts

**Width.** At height `Y` above the base, the triangle is `w(Y) = s - 2Y/√3` wide, for
`0 ≤ Y ≤ s√3/2`.

**Counting.** For any `Y`, let `N(Y)` be the number of squares meeting the horizontal line at
height `Y`. Every such square spans exactly `1` in the horizontal direction, because it is
axis-parallel and of side 1. The horizontal intervals of two such squares are disjoint: if they
overlapped, the squares would share a rectangle of positive area at height `Y`, contradicting
disjointness. All of them lie inside the triangle's cross-section at `Y`, which has length
`w(Y)`. Therefore

    N(Y) ≤ w(Y).

Note that `N(Y)` is an integer, which is where the argument bites.

## Proof

Number the squares and let `y_1 ≤ y_2 ≤ ... ≤ y_7` be their bottom edges, so square `i` occupies
the vertical interval `[y_i, y_i + 1]`. Put `y = y_1`, the lowest bottom edge; `y ≥ 0` because
the squares lie in the triangle.

Partition `[y, ∞)` into windows `W_t = [y + t, y + t + 1)` for `t = 0, 1, 2, ...`, and let

    K_t = number of squares with y_i ∈ W_t.

Every square has exactly one `y_i`, so `Σ_t K_t = 7`.

For a fixed `t`, take `Y = y + t + 1 - ε` with `0 < ε`. A square meeting the line at height `Y`
has `y_i < Y < y_i + 1`, so `y_i ∈ (y + t - ε, y + t + 1 - ε)`, which contains `W_t`. Hence
`K_t ≤ N(Y) ≤ w(Y) = s - 2(y + t + 1 - ε)/√3`. Letting `ε → 0` and using that `K_t` is an
integer,

    K_t ≤ s - 2(y + t + 1)/√3.

Now suppose for contradiction that `s < 4 + 2/√3`. Then

    K_t < 4 + 2/√3 - 2(y + t + 1)/√3 = 4 - 2(y + t)/√3 ≤ 4 - 2t/√3,

using `y ≥ 0`. As `K_t` is a non-negative integer:

| `t` | `4 - 2t/√3` | `K_t ≤` |
|---|---|---|
| 0 | 4 | 3 |
| 1 | 2.8453 | 2 |
| 2 | 1.6906 | 1 |
| 3 | 0.5359 | 0 |
| 4 | -0.6188 | 0 |

and `K_t = 0` for all larger `t`. So `Σ_t K_t ≤ 3 + 2 + 1 = 6 < 7`, contradicting `Σ_t K_t = 7`.

Therefore `s ≥ 4 + 2/√3`. The value is attained: the 4-2-1 rows of the record packing, with
bottom edges `0`, `1`, `2`, need the triangle to be 4 wide at height 1, that is
`s - 2/√3 ≥ 4`.

## What this does and does not give

It gives the exact record value for packings that are axis-parallel, for any number of squares
`n ≥ 7` in fact, since the same sum `3 + 2 + 1 = 6` bounds `Σ K_t` from above.

It gives nothing for packings with turned squares, and cannot be patched: a turned square meets a
horizontal line in a segment that can be arbitrarily short, so `N(Y) ≤ w(Y)` fails, and the
family really does use turns elsewhere (`squintri/3` turns squares by 15° and beats the row
value). The remaining problem is therefore exactly:

> show that at `n = 7` a turned square cannot beat `4 + 2/√3`.

## Formalisation notes

The Lean statement needs the axis-parallel hypothesis made explicit, for example

```lean
theorem squintri_7_row_bound (s : ℝ) (q : Packing 7 (Square 1) (RegularPolygon 3 s))
    (hpar : ∀ i, ∃ v : ℝ², q.embeddings i = shift v) :
    4 + 2 / √3 ≤ s
```

The pieces, in the order they should be built:

1. `mem_poly_iff` gives the width formula: `p ∈ RegularPolygon 3 s` and `p 1 = Y` imply
   `p 0 ∈ (Y·2/√3 - 2r, r)` with `r = s/(2√3)`, hence the cross-section has length `s - 2Y/√3`.
2. A square that is a translate is `{p | v 0 < p 0 < v 0 + 1 ∧ v 1 < p 1 < v 1 + 1}`; its
   vertical interval is `[v 1, v 1 + 1]` and its horizontal width is 1.
3. The counting lemma: at height `Y`, the squares meeting the line have pairwise disjoint
   horizontal intervals of length 1 inside a cross-section of length `w(Y)`, so there are at
   most `⌊w(Y)⌋` of them. `Finset` cardinality plus `linarith` on the interval endpoints.
4. The windows: `K_t` as a `Finset.card` over `{i | y_i ∈ [y + t, y + t + 1)}`, the partition
   `Σ_t K_t = 7`, and the four floor inequalities above. `nlinarith` handles the arithmetic once
   `√3 > 1.7` and `√3 < 1.75` are in context.
