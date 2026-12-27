# cirinpen/2: two unit circles in a regular pentagon

Arena value: `sqrt(5) + 2 sqrt(5 - 2 sqrt(5)) - 1 = 2.68915303351051`. The record carries
`trivial: true`, `found: false`, `proved: none`.

## The bound

`RegularPolygon 5 s` has inradius `r = s / (2 tan(pi/5))` and its five sides have outward normals
`n_i = (cos 2 pi i/5, sin 2 pi i/5)`.

Eroding by the unit disk (same argument as cirinhex/2, side by side): a centre `c` of a unit circle
inside the pentagon satisfies `n_i . c + 1 <= r` for every `i`, so both centres lie in the eroded
pentagon `P = {n_i . x <= rho}` with `rho = r - 1`.

`P` is the regular pentagon with inradius `rho`, circumradius `R = rho / cos(pi/5)`, vertices
`R v_j`. The bound on the two centres is the **diameter** of `P`, and for a pentagon the diagonal of
`P` beats its width in the vertex direction, so the half-plane relaxation of the hexagon proof is not
enough here (it gives `2.472 rho > 2.351 rho` and would only prove `s >= 2.6287`). Use the support
function instead. For a unit `u` and `x, y` in `P`,

`|x - y| = u . (x - y) <= h_P(u) + h_P(-u) = R (max_j v_j . u - min_j v_j . u)`

since the support function of a polygon is the max over its vertices. The five numbers `v_j . u` are
`cos` of five angles spaced `72` degrees apart, so the nearest vertex to `u` is at most `36` degrees
away and the nearest to `-u` likewise; writing those two angles as `alpha` and `beta` with
`alpha + beta = 180 - 72k` for some `k` and both at most `36` degrees,

`cos alpha + cos beta = 2 cos((alpha+beta)/2) cos((alpha-beta)/2) <= 2 cos 18`,

the last step because `(alpha+beta)/2 >= 18` degrees and `|alpha-beta| <= 36` degrees. Hence

`|x - y| <= 2 R cos(pi/10) = 2 (r - 1) sin(2 pi/5)/cos(pi/5)`,

and `|x - y| >= 2` gives `r >= 1 + cos(pi/5)/sin(2 pi/5)`, that is

`s >= 2 tan(pi/5) (1 + cos(pi/5)/sin(2 pi/5)) = 2.68915303351051`,

which is algebraically `sqrt(5) + 2 sqrt(5 - 2 sqrt(5)) - 1`.

Checked numerically: `2 tan(pi/5)(1 + cos(pi/5)/sin(2 pi/5)) = 2.6891530335105114`, and the record's
closed form evaluates to the same number to the last digit. The maximum over `u` of the spread
`max_j v_j . u - min_j v_j . u` divided by `2 sin(2 pi/5)` is `1.0000000000000002` on a grid of
7200 directions, so the width step is sharp.

## The arrangement

Two centres at the ends of a diagonal of the eroded pentagon, that is at the vertices between sides
`(0,1)` and `(2,3)`:

* `c_0 = (rho, rho tan(pi/5)) = (0.8506510213, 0.6180339887)`  (the golden ratio in the second slot)
* `c_1 = -(rho / cos(pi/5), 0) = (-1.0514622242, 0)`

`|c_1 - c_0| = 2.0` exactly, and the margins `r - n_i . c` are `1, 1, 2.1756, 2.9021, 2.1756` for
`c_0` and `1, 1, 2.1756, 2.9021, 2.1756` rotated for `c_1`: each centre is exactly one inside two
sides and more than one inside the rest.

## Lean plan

1. `pent_support`: `s / (2 * Real.tan (Real.pi / 5))` and the five trig values at `2 pi i/5`, which
   need `cos(pi/5) = (1 + sqrt 5)/4` and `sin(2 pi/5) = sqrt(10 + 2 sqrt(5))/4` (check which of these
   Mathlib already has; `Real.cos_pi_div_five` may exist).
2. `pent_erode` and `pent_five`, as in cirinhex/2, but with the support-function step:
   for a unit `u`, `|x - y| <= R (max_j v_j . u - min_j v_j . u)`, then the five-value spread bound.
   The spread bound is the new work: for each of the ten sectors of `u`, one `cos(a) + cos(b)` with
   `a + b = pi - k pi/5`.
3. `pent_diameter`: `|x - y| <= 2 (r - 1) sin(2 pi/5)/cos(pi/5)` for `x, y` in the eroded pentagon.
4. The arrangement and the closing algebra, as in cirinhex/2 (`div_le_iff_0` for dividing by the
   irrational).

Not started in Lean yet. The value is confirmed numerically and the argument is complete.
