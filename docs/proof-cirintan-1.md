# One unit circle in a right isosceles triangle needs legs 2 + √2

`cirintan/1` carries `2 + √2` with a proof on paper and no Lean proof. The shape is the triangle
`Tan leg = {p : p 0 > 0, p 1 > 0, p 0 + p 1 < leg}`: the right angle at the origin, legs along the axes.

## The three distances

A centre whose unit disk lies inside is at least one from each leg and at least `√2` from the
hypotenuse `p 0 + p 1 = leg`. So for one centre

    1 ≤ c 0,   1 ≤ c 1,   c 0 + c 1 ≤ leg − √2,

and adding the first two gives `2 ≤ leg − √2`, that is `leg ≥ 2 + √2`.

The distance to the hypotenuse is `(leg − c 0 − c 1)/√2`, and it is at least one exactly when
`c 0 + c 1 ≤ leg − √2`.

## The arrangement

At `leg = 2 + √2` the centre `(1, 1)` is exactly one from both legs and `2 = leg − √2` from the
hypotenuse: the disk is the inscribed circle.

The Lean file is [`threads/packing-arena/cirintan-1-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirintan-1-optimal/Proof.lean).
