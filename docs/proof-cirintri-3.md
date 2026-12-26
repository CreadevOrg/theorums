# Three unit circles in an equilateral triangle need side 2 + 2·√3

The value 2 + 2√3 = 5.46410… is on the record for `cirintri/3` with no proof attributed, and for
`cirintri/3` there was no lower bound either. The same computation settles both, and it is the
erosion of the triangle read as three distances that sum to a constant.

## The three distances

Take the triangle of side `s` about the origin, with outward normals `n₁, n₂, n₃` at 0°, 120° and
240°. Its inradius is `r = s/(2√3)`. A centre `c` whose unit disk lies inside satisfies
`c·nᵢ + 1 ≤ r` for each `i`: the disk cannot cross a side, and its radius is one.

Because `n₁ + n₂ + n₃ = 0`, the three numbers `uᵢ = c·nᵢ` sum to zero, so with `ρ = r - 1`

    uᵢ ≤ ρ  and  u₁ + u₂ + u₃ = 0,

which is to say the centres live in the triangle eroded by one, of inradius `ρ`.

## Two centres, two apart

For two centres `p, q` write `Δᵢ = uᵢ(q) - uᵢ(p)`. Then `ΣΔᵢ = 0`, and since `uᵢ ≥ -2ρ` we have
`|Δᵢ| ≤ 3ρ`. The normals satisfy `Σ nᵢnᵢᵀ = (3/2)I`, so

    ‖p - q‖² = (2/3)·ΣΔᵢ².

The largest `ΣΔᵢ²` with `|Δᵢ| ≤ 3ρ` and `ΣΔᵢ = 0` is `18ρ²`, at a vertex `(3ρ, -3ρ, 0)` of the
hexagon of possible differences. So `‖p - q‖² ≤ 12ρ²`. Disjoint circles give `‖p - q‖² ≥ 4`, hence
`ρ² ≥ 1/3`, `r ≥ 1 + 1/√3`, `s ≥ 2 + 2√3`.

Which configuration is extremal is worth naming: two centres at distance exactly `2ρ√3 = 2`, at
opposite corners of the eroded triangle, each one from two sides.

## The arrangement

At `s = 2 + 2√3` the eroded triangle has side exactly 2, and its vertices are 2 apart, so

    (-2√3/3, 0),  (√3/3, 1),  (√3/3, -1)

hold three unit circles in a triangle of side `2 + 2√3` — two of the three, or all three. With the
bound above, that is the value.

The Lean file is [`threads/packing-arena/cirintri-3-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirintri-3-optimal/Proof.lean).
