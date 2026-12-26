# Five unit circles in a square need side 2 + 2√2

`cirinsqu/5` carries `2 + 2√2` = 4.82843 on the record with **no proof attributed**. The proof is the
quadrant pigeonhole: five points in a square, four quadrants.

## The erosion

A centre of a packed unit disk is at least one from each side, so with `L = s − 2` the five centres lie
in the closed square of side `L` and are pairwise `2` apart.

## Four quadrants

Cut that square by its two middle lines. Each quadrant is a square of side `L/2`, so two centres in the
same quadrant are at most `L/√2` apart. Five centres, four quadrants: two share one, so
`2 ≤ L/√2`, `L ≥ 2√2`, `s ≥ 2 + 2√2`.

The classification is `quad`: `0`, `1` below the middle line, `2`, `3` above it, and `quad_iff` turns
an equality of quadrants into an equality of the two `≤ L/2` decisions, which is what `half_close`
needs.

## The arrangement

At `s = 2 + 2√2` the inner square has side `2√2`, and the four corners together with the centre,
`(1,1)`, `(1+2√2,1)`, `(1,1+2√2)`, `(1+2√2,1+2√2)`, `(1+√2,1+√2)`, are pairwise at least `2` apart:
`2√2` between corners and exactly `2` from a corner to the middle.

The Lean file is [`threads/packing-arena/cirinsqu-5-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirinsqu-5-optimal/Proof.lean).
