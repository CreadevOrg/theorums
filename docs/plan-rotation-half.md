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

## Route B is dead, and this is proved by a computation

Before writing any Lean, the obvious route was tested numerically. A packing satisfies, at every
height `Y`,

    the total horizontal length of the squares meeting the line at Y  ≤  w(Y) = s - 2Y/√3,

because their cross-sections are disjoint inside the triangle's cross-section, and
`y_i + (vertical extent) ≤ h`. Those two facts are the whole of the row bound's input. Treating
them alone as the problem, and minimising `s` over positions and turn angles, gives
`docs/rotation-relaxation.py`:

| n | rows, `θ = 0` | relaxation, `θ` free | record |
|---|---|---|---|
| 1 | 2.1547 | 2.1491 | 2.1547 |
| 2 | 3.1547 | 2.8674 | 3.1547 |
| 3 | 3.3094 | 3.2006 | 3.2321 |
| 7 | 5.1547 | 4.5917 | 5.1547 |

Two things follow.

**The relaxation is exact at `θ = 0`** — it reproduces the row bound to six decimals at `n = 3`
and `n = 7` — and loose as soon as turns are allowed.

**At `n = 3` the relaxation falls below a proved optimum** (3.2006 < 3.2321). The configuration
the script prints is feasible for the relaxation by construction, so this is not a search failure:
the relaxation itself is strictly loose whenever rotations are in play. The same holds at `n = 7`,
where a feasible relaxation point sits at 4.5917.

So no argument built from the per-height width bound can reach `4 + 2/√3`. Any such proof caps at
4.5917, which is 11% below the record. Route B, as written, cannot work, and neither can any
variant that only sums cross-sections.

## Why: the row bound runs on integrality

For an axis-parallel square the cross-section at any height is 0 or 1, so the width bound is a
statement about an *integer*: at most `⌊w(Y)⌋` squares cross the line. That is where `3, 2, 1, 0`
comes from, and the whole row bound is that integer count. A turned square has a continuous
cross-section, the count becomes a real sum, and the discreteness that made the argument sharp
disappears. This is not a technicality: it is the entire content of the gap.

## What is left, revised

* **A. Corner counting** still stands, but it needs a *discrete* step at the end, not another
  width sum. The hexagon has to be shown to hold at most four squares by something like "a convex
  region of width below 1 in some direction holds no unit square", applied to a shrinking family
  of sub-regions.
* **A′. Stability.** Show that a packing with `s < 4 + 2/√3` cannot have a turned square: turning
  one costs more room elsewhere than it saves. This is false at `n = 3` (the optimum there is
  turned by 15°), so the argument must use the `4-2-1` structure that only `n = 7` has. If it can
  be done at all, A1 finishes the proof immediately.
* **C. A weaker bound** is still available and still publishable, but note the ceiling: any
  argument of the cross-section kind tops out at 4.5917, so C should aim for the corner argument,
  which is not of that kind.

## Recommendation

Do C on the back of A: compute the corner constant exactly, prove the two lemmas, and see how far
the resulting bound goes. If it lands above `4.5` it is worth publishing, and the same lemmas are
the first two steps of the full A. Route B should not be started before A is exhausted, because
it needs a global optimisation over turns that is very unlikely to formalise without a search.

## What would falsify this plan

If the corner constant turns out to be so small that the hexagon argument gives less than the
area bound, A collapses and C has nothing to build on. Compute the constant first, in Python,
before any Lean.

## What the search says about the records

`docs/packing-search.py` is a penalty-based packing search (positions and turns, triangle
containment, separating-axis overlap). What it establishes and what it does not:

* It reproduces the `squintri/7` record: with turns free it converges to 5.156 against 5.1547.
  With one square forced to turn by at least 10° the best it finds is 5.2687, about 0.11 more, so
  a turned square does appear to cost real room.
* It is **too weak to test the small records**: at `n = 3` it finds 3.3047 while the true optimum
  is 3.2321, and it never finds the turned optimum. "No improvement found" from this search is
  therefore not evidence of anything.
* Probing `n = 8, 9, 10, 12, 13` just below their records found no feasible packing, but given the
  point above that is a null result, not a bound.

The honest summary: the record at `n = 7` is corroborated, the natural proof route is provably too
weak, and what remains is a search-based proof with interval arithmetic, a project in its own right.

`docs/proof-square-in-triangle.md` proves the one case that goes through by hand, that a unit
square needs a triangle of side `1 + 2/√3`; `squintri/1` is trivial on the site, so it is a lemma
rather than a deposit.
