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

## Done: `n = 6` and `n = 7`

Both are proved, in one file, `threads/packing-arena/cirincir-6-optimal/Proof.lean`:

1. **The angular pigeonhole** (`circle_pigeonhole`). Rather than sorting, the angles in `[0, 2π)` are
   bucketed into the `n` half-open sectors of width `w = 2π/n` by `Nat.floor` of `n·θ/2π`. If two
   angles share a sector they are within `w`. Otherwise the sector map is injective, hence a
   permutation of `Fin n`, and its inverse reindexes the angles by sector: the boosted sequence
   `G : ℕ → ℝ` has `G (k+1) - G k ≥ 0` and telescopes, so the `n` gaps including the wrapping one
   sum to `2π` (`Finset.sum_range_sub`) and the smallest is at most `w`. The wrapping case is
   reflected with `Real.cos_two_pi_sub`.
2. **The geometry** (`circle_six`). `Complex.arg` gives the two angles, `Complex.norm_mul_cos_arg`
   the coordinates, so `dot c i c j = ‖c i‖‖c j‖ cos (a i - a j) ≥ ‖c i‖‖c j‖/2` once the angle is at
   most `π/3`, and `dist² ≤ ‖c i‖² + ‖c j‖² - ‖c i‖‖c j‖ ≤ ρ²`. A centre at the origin is handled
   separately: every other centre is then two away, so `ρ ≥ 2` outright.
3. **The arrangements**: the hexagon of circumradius two, plus the origin for `n = 7` — `Q(sqrt 3)`
   arithmetic, closed by `fin_cases` and `nlinarith`.

`cirincir/8` stays out of reach of this route (`min(2, 1/sin(π/7)) = 2` gives only `R ≥ 3`, short of
3.30476). Eight circles need the ring of seven about a centre, which is a different argument: the
six ring neighbours of the centre are `2π/6` apart from each other, and with the seventh ring point
the angular pigeonhole has to be replaced by a counting argument on the ring.

## Next, and one trap

- `cirintan/3 = 4 + √2` is proved (`cirintan-3-optimal`).
- `cirintan/4 = 2 + 3√2` **cannot** be proved and is not even a valid lower bound: the four centres
  `(0,0), (2,0), (0,2), (2,2)` in the eroded triangle of leg `L = 4` are pairwise at least two apart,
  so `leg = 6 + √2 = 7.414` is feasible — worse than the recorded `6.243`, which means the record is
  the best known arrangement but not the optimum. Do not spend time on `kind = optimal` there; an
  *improvement* would need a packing with `leg < 2 + 3√2`, that is four centres in `L < 3√2`.
- The deposits `cirintan-3-optimal`, `cirincir-6-optimal` and `cirincir-7-optimal` are certified and
  their payloads are attached; `tools.theorums submit <id> --send` needs `PA_KEY` (or
  `PA_KEY_FILE`), which was not available in this environment.
- `cirincir/8 = 1 + 1/sin(π/7)` needs the ring argument sketched above.
