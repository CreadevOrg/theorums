# Three unit circles in an equilateral triangle need side 2 + 2·√3

Both `cirintri/2` and `cirintri/3` carry the value `2 + 2√3` = 5.46410 with no proof attributed,
and `/3` had no lower bound at all. The same computation gives both.

## The erosion

The container `RegularPolygon 3 s` is the triangle about the origin with the three outward normals
at `0°, 120°, 240°`; its inradius is `r = s / (2·tan(π/3)) = s/(2√3)`. A centre whose open unit
disk lies in the triangle is at least one from each side — the three distances are `a, b, c` with

    a + b + c = 3r,

a constant. Write `uᵢ = r - (distance to side i)`, so each `uᵢ ≤ r - 1 =: ρ` and `u₁ + u₂ + u₃ = 0`.

## Two centres at least two apart

For points `p, q` in the eroded region, put `Δᵢ = uᵢ(q) - uᵢ(p)`. Then `ΣΔᵢ = 0`, the three
linear forms satisfy `uᵢ ≥ -2ρ`, so `|Δᵢ| ≤ 3ρ`, and

    ‖p - q‖² = (2/3)·ΣΔᵢ²,

since `Σ nᵢnᵢᵀ = (3/2)I` for the three unit normals at 120°. The sum of squares is at most
`2·(3ρ)²` — its maximum over the hexagon `|Δᵢ| ≤ 3ρ, ΣΔᵢ = 0` sits at a vertex — so
`‖p - q‖² ≤ 12ρ²`. Disjoint circles give `‖p - q‖ ≥ 2`, hence `ρ ≥ 1/√3`, that is
`r ≥ 1 + 1/√3` and `s ≥ 2 + 2√3`.

## The arrangement

The eroded triangle has side `2` and its three vertices are `2` apart, so two or three centres
there give the arrangement at `s = 2 + 2√3` exactly: `(-2√3/3, 0)`, `(√3/3, 1)`, `(√3/3, -1)`.

## Deposited

Submission 7825, `verified` on 26 December 2026.
