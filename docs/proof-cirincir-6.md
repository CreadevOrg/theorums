# Six and seven unit circles in a circle of radius three

`cirincir/6` and `cirincir/7` both carry the value `3` with no proof and no lower bound at all, so
these are the first Lean proofs of either value (Graham proved both in 1968).

## The angular pigeonhole

The classical Fejes Tóth bound: `n` centres in a disk of radius `ρ`, pairwise two apart. If some
centre sits at the origin, every other one is at distance at least two, so `ρ ≥ 2` at once.
Otherwise look at the arguments of the `n` centres. Cutting the circle into `n` equal sectors of
width `w = 2π/n` gives two cases:

* two arguments in one sector, and then they are within `w`;
* one argument per sector, and then the arguments are cyclically ordered by sector, so the `n` gaps
  between consecutive arguments (including the wrapping one) are nonnegative and sum to `2π`.

Either way some pair of arguments is within `w` of each other, circularly. In the second case the
argument is that the sum of the `n` gaps is a telescoping sum equal to `2π`, so the smallest gap is
at most `2π/n`; the wrapping gap is handled by `cos (2π - x) = cos x`.

## The geometry

Two centres at radii `r, s ≤ ρ` with angle `φ ≤ π/3` between them have

    d² = r² + s² - 2rs cos φ ≤ r² + s² - rs ≤ ρ²,

so `d ≥ 2` forces `ρ ≥ 2`. Since `d²` is `r² + s² - rs` at worst, and that quadratic is convex on
the square `[0, ρ]²` with maximum `ρ²` at the corners, the bound is sharp at `ρ = 2`. For `n ≥ 6`
we have `2π/n ≤ π/3`, hence `cos ≥ 1/2`, and both `n = 6` and `n = 7` give `ρ ≥ 2`, that is `R ≥ 3`.

## The arrangements

At radius three the six centres of a regular hexagon of circumradius two fit, with distances `2` and
`2√3`; for seven circles one more sits at the centre. Both are tight.

The Lean file is [`threads/packing-arena/cirincir-6-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirincir-6-optimal/Proof.lean).
