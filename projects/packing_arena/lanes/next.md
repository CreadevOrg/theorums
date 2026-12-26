# Next: the smallest angular gap, for five, six and seven circles

`cirincir/4` is proved (submission 4721, verified). Of the rest: `cirincir/5` is **closed** — a
submission of a `1 + √2` bound was declined with "no bound is needed: 1+sqrt(50+10*sqrt(5))/5 is
already proved optimal", so that value already has an optimality proof on file from someone else.
`cirincir/6`, `/7` and `/8` still have **no proof attributed and no lower bound at all**:

| n | value on the record | radius `ρ = R - 1` needed |
|---|---|---|
| 5 | `1 + sqrt(50+10*sqrt(5))/5` = 2.70130 | `1/sin(36°)` = 1.70130 |
| 6 | 3 | 2 |
| 7 | 3 | 2 |
| 8 | `1 + 1/sin(pi/7)` = 3.30476 | `1/sin(pi/7)` = 2.30476 |

## The argument, and the case nobody mentions

Sort the centres by angle about the origin and take the two bounding the smallest gap `φ`; the `n`
gaps sum to `2π`, so `φ ≤ 2π/n`. For that pair, with radii `r, s ≤ ρ` and `c = cos(2π/n)`,

    4 ≤ ‖p - q‖² = r² + s² - 2rs·cos φ ≤ max(ρ², 2ρ²(1 - c)).

The maximum of `r² + s² - 2crs` over the square `0 ≤ r, s ≤ ρ` is at a corner: `2ρ²(1-c)` at
`(ρ, ρ)`, and `ρ²` at `(ρ, 0)`. So

    ρ ≥ min(2, 1/sin(π/n)),

that is, `R ≥ 1 + min(2, 1/sin(π/n))`. The second corner is why the ring bound alone is false: a
centre near the origin is at distance `≈ ρ` from every other one, and `2ρ sin(φ/2)` says nothing
about it. `ρ ≥ 2` covers that corner.

- n = 5: `min(2, 1.7013) = 1.7013` — the recorded value, but the case is closed.
- n = 6: `min(2, 2) = 2` — exactly the recorded value, and this route is the way in.
- n = 7: `min(2, 2.3048) = 2` — exactly the recorded value, and this route is the way in.
- n = 8: `min(2, 2.6131) = 2` — only `R ≥ 3`, short of 3.30476. Eight circles need the ring of
  seven about a centre, which is a different argument. Leave it.

So one formalisation gives two exact values that are still open, `n = 6` and `n = 7`. Note that a
bound below the area bound is refused by the reviewer: `sqrt 6` and `sqrt 7` are both above
`1 + sqrt 2`, so the `n = 6, 7` deposits have to reach the value, not just improve on nothing.

## What has to be built

1. **The angular pigeonhole.** For `n` points in the plane, all nonzero, there are two whose
   directions differ by at most `2π/n` in the circular sense. The clean route in Lean is to sort
   the angles: `n` reals in `[0, 2π)` have `n` cyclic gaps summing to `2π`, so the smallest is at
   most `2π/n` (this covers the evenly spaced extremal case with equality, which a bucket
   pigeonhole does not). Then `‖p - q‖² = r² + s² - 2rs·cos θ` with `cos θ ≥ cos(2π/n)`,
   from `Real.cos_le_cos_of_nonneg_of_le_pi` and `0 ≤ θ ≤ 2π/n ≤ π` for `n ≥ 2`.

   `Complex.arg` and `Real.Angle` are the available tools; `Real.Angle` behaves better on the
   circle (`x ≠ 0 → Complex.exp (I * x.arg) = x / ‖x‖`).

2. **The quadratic corner.** `r, s ∈ [0, ρ] → r² + s² - 2crs ≤ max(ρ², 2ρ²(1-c))` for `c ∈ [0,1]`
   — `nlinarith`, after splitting on `s ≤ r` and on `2c ≤ 1`.

3. **The arrangement**, for the `IsLeast` statement rather than a bare lower bound: the ring
   centres at `ρ·(cos(2πk/n), sin(2πk/n))` with `ρ = 1/sin(π/n)`, which needs
   `sin(π/5)`, `sin(π/6) = 1/2` and `sin(π/7)` (the fields `Q(sin(π/5))`, `Q`, `Q(sin(π/7))`).
   For `n = 6` the ring has radius 2 and the arithmetic is `Q(sqrt 3)`.

Step 1 is the work; steps 2 and 3 are an afternoon each.
