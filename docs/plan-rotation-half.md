# The rotation half of squintri/7

Route A for `squintri/7` is now half done: `docs/proof-row-bound.md` proves, and
`threads/packing-arena/squintri-7-row-bound/Proof.lean` formalises, that seven **axis-parallel**
unit squares force `s ≥ 4 + 2/√3`. This note is about what is left.

## The gap, stated exactly

> Show that no packing of seven unit squares in `RegularPolygon 3 s`, turned or not, has
> `s < 4 + 2/√3`.

## What is known

* The record is attained axis-parallel: 4-2-1 rows, bottom edges `0, 1, 2`, and at height 1 the
  triangle is exactly 4 wide. Verified from the record's own coordinates.
* Turning helps elsewhere in the family: `squintri/3` turns two squares by 15° and beats the
  row value (`3/2 + √3 = 3.232` against `2 + 4/√3 = 3.309`). So **no general lemma of the form
  "rotations never help" can exist**, and the argument must use something specific to seven.
* The row bound's proof fails for turned squares in one precise place: a turned square meets a
  horizontal line in a segment that can be arbitrarily short, so "the squares meeting a line have
  disjoint unit intervals" is false, and the integral of the counting function no longer controls
  the count.

## Three routes, with the first lemma each one needs

### A. Corner counting

Cut the three corners off `T` by lines parallel to the opposite side at distance `1` from each
vertex, leaving a hexagon `H`. A unit square, turned or not, whose centre is in a corner region
must have its circumradius `√2/2` inside the 60° wedge, which costs the wedge at least a fixed
depth; and `H` is narrow.

*First lemma needed:* "a 60° wedge of depth `d` contains a unit square only if `d ≥ 3/4`" (or
whatever the exact constant is — compute it before writing Lean). Then at most 3 squares sit in
the corners, and the other 4 live in `H`, where a counting argument of the row-bound type applies
with a smaller width function.

*Difficulty:* medium. The geometry is elementary but the constant needs care, and the case split
on which squares are in corners is combinatorial.

### B. Deficit accounting

For a square turned by `θ`, the horizontal cross-section is a tent function of integral `1` and
maximum width `cos θ + sin θ`. At every height the cross-sections of the squares are disjoint
inside the triangle's cross-section, so integrating gives back the area bound, which is `4.0207`
and far too weak. The only way to improve is to charge the *ends* of each tent: near its top and
bottom a turned square uses very little width, so it must be paired with a neighbouring square
that does not.

*First lemma needed:* a lower bound on the total area wasted in any packing of seven squares
whose total turn is non-zero. If that waste is at least `0.33`, the area bound improves past
`5.15` and the case closes.

*Difficulty:* high, and it may simply be false for small total turn. This is where Hosono's
computer search would live.

### C. Weaker but honest bound

Prove `s ≥ c` for the best `c` a corner argument gives, publish it as a lower bound, and treat
the record as out of reach. The site publishes weaker bounds (it published `√(28/√3)`), so this
is real output even though it earns no `proved` credit.

*Difficulty:* low to medium. Route A's first lemma plus a counting argument would already beat
`4.0207`.

## Recommendation

Do C on the back of A: compute the corner constant exactly, prove the two lemmas, and see how far
the resulting bound goes. If it lands above `4.5` it is worth publishing, and the same lemmas are
the first two steps of the full A. Route B should not be started before A is exhausted, because
it needs a global optimisation over turns that is very unlikely to formalise without a search.

## What would falsify this plan

If the corner constant turns out to be so small that the hexagon argument gives less than the
area bound, A collapses and C has nothing to build on. Compute the constant first, in Python,
before any Lean.
