# Packing Arena: where the work stands

Read this first. It indexes the rest.

## What the arena is

3944 cases: 144 families (piece × container) with up to 50 values of n each. Each case carries a
record (the best known packing) and optionally a proof that the record is optimal.

* 758 cases earn nothing: they are `trivial` (no attribution on Friedman's page) or `fills` (the
  pieces tile the container, so no proof is needed).
* **3186 are non-trivial and unproved.** All of them are exotic shapes: tans, triangles, L's,
  pentagons, octagons, heptagons, crosses, T-pieces. The classical families — circles in a square,
  squares in a square, squares in a triangle up to n = 7 — are proved in the literature.

So the arena is not a space to sweep. It is 3186 separate research problems, each of which needs
its own idea. `labs/target-selection.md` has the survey and the bounds that exist.

## Results in this repository

| what | where | state |
|---|---|---|
| seven axis-parallel squares need side `4 + 2/√3` | `threads/packing-arena/squintri-7-row-bound/Proof.lean` | proved, no sorries, checked by `lake env lean` only |
| the row bound on paper | `docs/proof-row-bound.md` | proved |
| a unit square needs a triangle of side `1 + 2/√3` | `docs/proof-square-in-triangle.md` | proved; `squintri/1` is trivial so it is a lemma, not a deposit |
| lower bound `√(28/√3)` for `squintri/7` | `threads/packing-arena/squintri-7-lower-bound/` | deposited, pending on the site |
| `squintri/7` arrangement | `threads/packing-arena/squintri-7-arrangement/` | judged, not deposited (the coordinates are not a record) |
| `taninsqu/8` optimality | `threads/packing-arena/taninsqu-8-optimal/` | refused by the site: `fills`, nothing to prove |

## Dead ends, and why

Each of these was measured, not assumed. Do not restart them without reading the note.

* **The rotation half of `squintri/7`.** The cross-section relaxation that keeps only the per-height
  width bound is exact for axis-parallel squares (5.1547) and provably loose otherwise: it admits
  4.5917 at n = 7, and 3.2006 at n = 3 where the proved optimum is 3.2321. No argument of that kind
  can reach the record. `labs/plan-rotation-half.md`.
* **Branch and bound for the rotation half.** Fixed axis sets are unsound, the Lipschitz test never
  terminates, and the grid-plus-slack test never terminates either, because pruning needs all 21
  parameters small at once. `labs/scoping-branch-and-bound.md`.
* **Local search as evidence.** It misses the `squintri/3` optimum by 0.07 and cannot even find the
  known `triinsqu/7` packing at side 2. It generates candidates; it proves nothing.

## The one structural tool that worked

Axis-parallel pieces have integer cross-sections, so the width bound at each height is a statement
about a count: at most `⌊w(Y)⌋` pieces cross the line at height `Y`. For unit squares in a triangle
that gives `n ≤ ∫⌊s - 2Y/√3⌋ dY`, which is the row bound and meets the `squintri/7` record exactly.
The same bound exists for dominoes and L-trominoes, in triangles and in squares, but in every other
case it matches a trivial case or one that is already proved.

The lesson: the technique is real, and it has been mined out.

## How to pick the next case

1. Read the record. If it has `trivial`, `fills` or `proved`, walk away.
2. Compute the bounds in `labs/target-selection.md`. If one of them meets the record, that is a
   proof, not a search.
3. Otherwise the case needs new geometry. That is a research problem, and it should be chosen for
   the idea, not for the family size.

## Open questions worth a session

* `triinsqu/7`: seven unit equilateral triangles in a square have record exactly `2`, no proof, and
  the project's own family note says n = 5 to 15 are unknown. A proof of `s ≥ 2` would be new.
* `triinsqu/4`: record `1 + 1/√3`, also unproved.
* `taninsqu`: unproved throughout, with a clean two-tans-per-unit-square structure that the fills
  cases exploit. Nothing here has been tried beyond the bounds above.
