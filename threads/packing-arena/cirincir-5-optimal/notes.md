# Five unit circles in a circle need radius 1 + √(50+10√5)/5

The value `1 + √(50+10√5)/5 = 1 + 1/sin(π/5) = 2.70130…` is Graham's 1968 result. It had no Lean
proof; this is one, and it is the `n = 5` case of a single argument that also covers `n = 4` and
`n = 6`.

## The angular pigeonhole, now with the right corner

`n ≤ 6` centres in a disk of radius `ρ`, pairwise two apart. Two of them subtend an angle of at most
`w = 2π/n ≤ π/3` (the pigeonhole of `cirincir-6-optimal/Proof.lean`, on the sector `Nat.floor
(n θ / 2π)` of each angle). With radii `r, s ≤ ρ` and `c = cos w`,

    p - q‖² = r² + s² - 2rs·cos w  and  r² + s² - 2rs·c ≤ 2ρ²(1 - c),

the latter because `2ρ²(1-c) - (r²+s²-2rsc) = (ρ²-r²) + (ρ²-s²) - 2c(ρ²-rs)` and
`2c(ρ²-rs) ≤ ρ²-rs` once `2c ≤ 1`. So

    4 ≤ ‖p - q‖² ≤ 2ρ²(1 - cos(2π/n)) = 4ρ²sin²(π/n),

that is `ρ ≥ 1/sin(π/n)`. For `n = 5` that is `1/sin(π/5) = √(50+10√5)/5`, so `R ≥ 1 + √(50+10√5)/5`.

The one hypothesis to check is `cos(2π/n) ≤ 1/2`, which is `2π/n ≥ π/3`, that is `n ≤ 6`. This is
why the same argument gives the exact values for `n = 4, 5, 6` and nothing for `n ≥ 7`, where the
corner `(ρ, 0)` of the square `[0, ρ]²` takes over and only `ρ ≥ 2` comes out.

## The arrangement

Five centres on a circle of radius `ρ` at angles `2πk/5`, `k = 0, …, 4`. They are `ρ` from the origin
and `2ρ sin(πk/5)` apart for `k = 1, …, 4`; the smallest is `k = 1`, at `2ρ sin(π/5) = 2`.

The Lean file is [`threads/packing-arena/cirincir-5-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirincir-5-optimal/Proof.lean).
The general statement `circle_lower` there is exactly the `n ≤ 6` bound, and specialising it is the
route to `cirincir/4` (already proved) and `cirincir/6`.

## Why this one

`cirincir/5` is `proved` on paper (Graham 1968) with no Lean proof, so the record's `first_lean_proof`
is empty. A weaker lower bound is refused by the reviewer ("no bound is needed: …
is already proved optimal"), so only the full `IsLeast` is worth depositing.
