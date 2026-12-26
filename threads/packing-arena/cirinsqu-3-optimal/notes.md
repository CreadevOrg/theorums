# Three unit circles in a square need side 2 + (sqrt(2) + sqrt(6))/2

Status: draft. The argument is complete on paper and checked numerically; the Lean file is the next
step, not written yet.

## The value

The record says `2+1/sqrt(2)+sqrt(6)/2`, which is `2 + (sqrt 2 + sqrt 6)/2 = 3.93185...`, with
`trivial: true` (the arrangement is a piece of no tiling; the flag only says nobody is credited) and
no `proved`.

Write `c = (sqrt 2 + sqrt 6)/2 = 1.93185...` and `e = (sqrt 6 - sqrt 2)/2 = 0.51763...`. Then

    c^2 = 2 + sqrt 3,  e^2 = 2 - sqrt 3,  c e = 1,  c - e = sqrt 2.

## The arrangement

In the square `[0, 2 + c]^2` put the three centres at

    A = (1, 1),  B = (1 + c, 1 + e),  C = (1 + e, 1 + c).

Each is at least one from every side, because `0 <= e <= c` puts `B` and `C` in `[1, 1 + c]^2`.
Pairwise distances: `|AB| = |AC| = 2` by `c^2 + e^2 = 4` (check: `c^2 + e^2 = 4 + 0 = 4`), and
`|BC| = sqrt 2 (c - e) = 2` by `c - e = sqrt 2`. So the three unit disks fit in the square of side
`2 + c`.

## The lower bound

Three centres pairwise at distance at least two, so the three unit disks have disjoint interiors.

**Step 1, a corner.** Let `W` and `H` be the width and the height of the axis-aligned bounding box
of the three centres, so `max(W, H) <= w` for a container of inner side `w = s - 2`. Each of the four
sides of that box carries a centre (it is minimal) and there are three centres, so some centre lies
on two sides. Two opposite sides would mean `W = 0` or `H = 0`, so the two sides are adjacent and
that centre is at a corner. Translate and reflect it to the origin. The other two centres are then

    B, C in [0, W] x [0, H],  |B| >= 2,  |C| >= 2,  |B - C| >= 2.

**Step 2, the corridor.** Assume `H <= W` (else swap the axes). If `W >= 2` then `W >= 2 > c` and
there is nothing to prove, so `W < 2` and `H < 2`. Write `B = (b, b')` and `C = (c1, c2)`.

* `b' <= H` and `b^2 + b'^2 >= 4` give `b >= sqrt(4 - H^2)`; the same for `c1`. Hence
  `|b - c1| <= W - sqrt(4 - H^2)`.
* `b <= W` and `b^2 + b'^2 >= 4` give `b' >= sqrt(4 - W^2)`; the same for `c2`. Hence
  `|b' - c2| <= H - sqrt(4 - W^2)`.

Therefore

    4 <= |B - C|^2 <= (W - sqrt(4 - H^2))^2 + (H - sqrt(4 - W^2))^2.

**Step 3, two sines.** Write `W = 2 sin A` and `H = 2 sin B` with `A, B` in `[0, pi/2]`; then
`B <= A` because `H <= W`, and `sqrt(4 - W^2) = 2 cos A`, `sqrt(4 - H^2) = 2 cos B`. Expanding,

    (W - 2 cos B)^2 + (H - 2 cos A)^2 = 8 - 2 (W * 2 cos B + H * 2 cos A) = 8 - 8 sin(A + B),

because `2 sin A cos B + 2 sin B cos A = 2 sin(A + B)`. The inequality above is then
`sin(A + B) <= 1/2`. Also `|B - C| <= 2` is impossible, so `W^2 + H^2 >= 4`, that is
`sin^2 A + sin^2 B >= 1`.

If `A + B <= pi/6` then `A, B <= pi/6`, so `sin^2 A + sin^2 B <= 1/2`, which contradicts the last
line. So `A + B >= 5 pi/6`, hence `A >= 5 pi / 12` and

    W = 2 sin A >= 2 sin(5 pi / 12) = 2 (sqrt 6 + sqrt 2)/4 = c.

So `w >= c` and `s = 2 + w >= 2 + c`, which is the arrangement's value.

## What was checked numerically

* The value and the arrangement: `c^2 + e^2 = 4`, `c - e = sqrt 2`, so all three distances are two.
* The step 3 inequality, which is the only place where a constant could hide: for
  `0 <= H <= W <= c` with `W^2 + H^2 >= 4`, the minimum of `W sqrt(4 - H^2) + H sqrt(4 - W^2)` on a
  grid of 800 000 points is 2.0359, at `(W, H) = (1.9309, 1.9274)`, above the threshold two. The
  equality case is `W = H = c`.

## What the Lean file will need

* The corner step: a minimal axis-aligned box of a `Finset` of three points, with the four extreme
  sides and the pigeonhole. This is the fiddly part, not the inequality.
* The corridor step: square roots of `4 - H^2`, monotone in the coordinates.
* The sine substitution: `Real.sin_arcsin` on `[0, 1]`, `Real.sin_add`, `Real.sin_le_one`,
  monotonicity of `sin` on `[0, pi/2]`, and `sin(5 pi / 12) = (sqrt 6 + sqrt 2)/4`.
* The arrangement: the three centres above, `disk_inside_square` from `cirinsqu-2-optimal`, and
  `circle_images_disjoint` with the pairwise distances.
