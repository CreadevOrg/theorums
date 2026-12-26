# Two unit circles in a square need side 2 + √2

`cirinsqu/2` carries `2 + √2` = 3.41421 on the arena record with **no proof attributed**: the value is
a best-known arrangement. The lower bound here is a one-line diagonal, and the arrangement is the
diagonal itself.

## The erosion

A centre of a packed unit disk is at least one from each side of the square, so with `L = s − 2` the
`n` centres lie in the closed square of side `L`, and two of them are `2` apart.

## Two centres, one square

Two points of a square of side `L` are at most `L√2` apart, so `2 ≤ L√2`, `L ≥ √2`, `s ≥ 2 + √2`.
This is sharp: the centres `(1, 1)` and `(1 + √2, 1 + √2)` are `2` apart, and at `s = 2 + √2` they sit
one from every side.

The Lean file is [`threads/packing-arena/cirinsqu-2-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirinsqu-2-optimal/Proof.lean).
