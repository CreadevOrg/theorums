# Three unit circles in a right isosceles triangle need leg 4 + √2

`cirintan/3` carries the value `4 + √2` = 5.41421 with no proof attributed and no lower bound at
all, so this is a first proof.

## The erosion

`Tan leg` is the open triangle `x > 0`, `y > 0`, `x + y < leg`. A centre whose unit disk lies inside
is at least one from each of the three sides, so with `X = x − 1`, `Y = y − 1` the centres live in
the triangle

    X ≥ 0,  Y ≥ 0,  X + Y ≤ L,    L = leg − 2 − √2.

## Three centres, six units apart

The point is that a *pair* only gives `L ≥ √2`: two centres at the ends of the hypotenuse are
`L√2` apart, and `L ≥ √2` is far from `L ≥ 2`. Three centres are what is needed, and the right tool
is the pigeonhole on `X − Y`.

For a centre, `|X − Y| ≤ X + Y ≤ L`, so the three values of `X − Y` lie in `[−L, L]`. Among three
numbers in an interval of length `2L`, two are within `L` of each other — either two are nonnegative
or two are nonpositive. Take that pair. Then with `s = X + Y` and `u = X − Y`,

    d² = ΔX² + ΔY² = (Δs² + Δu²)/2 ≤ L²,

because `|Δs| ≤ L` (both `s` lie in `[0, L]`) and `|Δu| ≤ L` (the pigeonhole). Disjoint circles give
`d ≥ 2`, so `L ≥ 2` and `leg ≥ 4 + √2`.

Both parts are tight: against the pigeonhole, the extremal configuration `(0,0)`, `(2,0)`, `(0,2)`
has `u = 0, 2, −2`, and the pair with `u = 0, 2` spans exactly `L = 2`.

## The arrangement

At `leg = 4 + √2` the inner triangle has `L = 2` and the three centres

    (1, 1),  (3, 1),  (1, 3)

are at distances `2, 2, 2√2`, each one from two sides and one from the hypotenuse.

The Lean file is [`threads/packing-arena/cirintan-3-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirintan-3-optimal/Proof.lean).
