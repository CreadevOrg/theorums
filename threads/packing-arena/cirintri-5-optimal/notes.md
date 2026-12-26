# Five unit circles in an equilateral triangle need side 4 + 2√3

`cirintri/5` carries the value `4 + 2√3` = 7.46410 as *proved on paper* with no Lean proof, so
this is a formalisation, not a new bound.

## The erosion

A centre whose unit disk lies inside the open triangle is at least one from each of the three
sides. Writing `D i p` for the distance from `p` to side `i`, that means `D i p ≥ 0`, and the three
distances satisfy the affine relation

    D 0 p + D 1 p + D 2 p = 3 (R − 1),      R = s / (2√3) the inradius of the triangle,

so with `M = R − 1` the centres live in the inner equilateral triangle of inradius `M` and side
`s − 2√3 = 2√3 M`.

## Five centres, four pieces

Cut the inner triangle by the medial subdivision into four congruent equilateral triangles of side
`√3 M`. Each piece is described by one linear condition on the `D i` (a corner piece at side `i` is
`D i ≥ 3M/2`; the middle piece is `D i ≤ 3M/2` for all `i`). Five centres, four pieces: two centres
`p`, `q` share a piece, and in any piece

    |D i p − D i q| ≤ 3M/2   for each i.

Because `D 0`, `D 1`, `D 2` are `120°` apart as linear functionals, the coordinate differences are
`Δ0 = a + b` and `Δ1 = (b − a)/√3` in terms of `a = D 1 p − D 1 q`, `b = D 2 p − D 2 q`, hence

    d² = Δ0² + Δ1² = (4/3)(a² + ab + b²).

On the hexagon `|a|, |b|, |a+b| ≤ 3M/2` one has `a² + ab + b² ≤ 9M²/4` (the maximum is at the
vertices, e.g. `a = 3M/2`, `b = 0`), so `d ≤ √3 M`. Disjoint circles need `d ≥ 2`, so `M ≥ 2/√3`
and `s = 2√3 (M + 1) ≥ 4 + 2√3`.

The bound is sharp: the extremal pair is `d = √3 M = 2`, and the single column of five circles below
attains it.

## The arrangement

At `s = 4 + 2√3` the inner triangle has `M = 2/√3`, side `4`, and the five centres

    (2/√3, −2), (2/√3, 0), (2/√3, 2), (−1/√3, −1), (−1/√3, 1)

are pairwise exactly `2` apart: `2` inside each column and `√(3 + 1) = 2` between the columns.

The Lean file is [`threads/packing-arena/cirintri-5-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirintri-5-optimal/Proof.lean).
