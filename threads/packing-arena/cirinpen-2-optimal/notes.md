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

## Lean state (2026-12-27)

`trig.lean` is checked against Lean 4 + this Mathlib: the head of the challenge, then the four
radical facts the pentagon needs

* `sq5`, `pos5`: `(sqrt 5)^2 = 5`, `0 < sqrt 5`;
* `psin36 : sin (pi/5) = sqrt (10 - 2 sqrt 5) / 4` — Mathlib has `cos_pi_div_five` but no
  `sin_pi_div_five`, so square, `nlinarith`, and take the positive root;
* `pcos72 : cos (2 pi/5) = (sqrt 5 - 1) / 4` from `cos_two_mul`;
* `psin72 : sin (2 pi/5) = sqrt (10 + 2 sqrt 5) / 4` from `sin_two_mul`.

Two Lean lessons: `√(a/16) = √a/4` is not a `rw [sqrt_div_self]` (that lemma is `√(x/x) = 1`), so
square both sides and use `Real.sqrt_sq`; and `exact` after a `rw` loses the implicit `x` of
`Real.sqrt_sq`, so keep `rw [← hsq, Real.sqrt_sq (by …)]` on one line.

Remaining: the erosion (`pent_erode`, five sides), the width bound
(`|x - y| <= R' (max_j v_j . u - min_j v_j . u) <= 2 R' sin(2 pi/5)`, the last step being
`(v_i - v_j) . u <= |v_i - v_j| <= 2 sin(2 pi/5)` by Cauchy-Schwarz and the diagonal of the
pentagon being its longest chord — a finite check over ten pairs), `pent_diameter`, the arrangement
`(rho, 1/(2 cos(pi/5)))` and `(-1/sin(2 pi/5), 0)` with
`rho = (1 + sqrt 5)/sqrt(10 + 2 sqrt 5)`, and the closing algebra to
`sqrt 5 + 2 sqrt(5 - 2 sqrt 5) - 1`.
