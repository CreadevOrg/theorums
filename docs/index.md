# theorums

Verified results for packing problems, and the machinery that produces them.

## Proved here

* [Seven axis-parallel squares need a triangle of side 4 + 2/√3](proof-row-bound.md) — the row
  bound, with the Lean proof in
  [`threads/packing-arena/squintri-7-row-bound`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/squintri-7-row-bound).
* [A unit square needs a triangle of side 1 + 2/√3](proof-square-in-triangle.md) — over all
  orientations, by summing the three width constraints.
* [Two unit circles need a tan of leg 2 + 2√2](proof-cirintan-2.md) — with the Lean proof in
  [`threads/packing-arena/cirintan-2-optimal`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirintan-2-optimal).
* [Two unit circles need a square of side 2 + √2](proof-cirinsqu-2.md) — the record has no
  optimality proof at all, so this is a first proof as well as a first Lean proof, in
  [`threads/packing-arena/cirinsqu-2-optimal`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirinsqu-2-optimal).
* [Two unit circles need a circle of radius 2](proof-cirincir-2.md) — the lower bound on file was
  `1.7071`; this proves the value, in
  [`threads/packing-arena/cirincir-2-lower-bound`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirincir-2-lower-bound).
* [Four unit circles need a circle of radius 1 + √2](proof-cirincir-4.md) — four plane vectors
  cannot be pairwise obtuse, which replaces the angular argument for four circles, in
  [`threads/packing-arena/cirincir-4-optimal`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirincir-4-optimal).
* [Three unit circles need a circle of radius 1 + 2/√3](proof-cirincir-3.md) — tight from one
  sum-of-squares identity, in
  [`threads/packing-arena/cirincir-3-lower-bound`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirincir-3-lower-bound).
* [Five unit circles need a circle of radius 1 + √(50+10√5)/5](proof-cirincir-5.md) — Graham's
  1968 value, the `n = 5` case of `cos(2π/n) ≤ 1/2` making `(ρ, ρ)` the binding corner, in
  [`threads/packing-arena/cirincir-5-optimal`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirincir-5-optimal).
* [Six unit circles need a circle of radius 3](proof-cirincir-6.md) and [seven need the same](proof-cirincir-7.md) —
  an angular pigeonhole into sectors `[2πk/n, 2π(k+1)/n)`, in
  [`threads/packing-arena/cirincir-6-optimal`](https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/cirincir-6-optimal).
* [Three unit circles need a triangle of leg 4 + √2](proof-cirintan-3.md) — eroding the triangle
  turns the three side distances into one sum.
* [Two or three unit circles in an equilateral triangle need side 2 + 2√3](proof-cirintri-2.md) — the distances to the three sides sum to a constant, and two centres two apart inside the eroded triangle force the side ([/3](proof-cirintri-3.md)).
* [One unit circle in a right isosceles triangle needs legs 2 + √2](proof-cirintan-1.md) — one from
  both legs and √2 from the hypotenuse.
* [Two unit circles in a square need side 2 + √2](proof-cirinsqu-2.md) — the diagonal; and
  [five need 2 + 2√2](proof-cirinsqu-5.md) — five centres in four quadrants of the eroded square.
* [Five and six unit circles in an equilateral triangle need side 4 + 2√3](proof-cirintri-5.md) — the
  medial subdivision of the eroded triangle gives four pieces for five centres, and the side distances
  turn the metric bound into one quadratic form ([six](proof-cirintri-6.md)).

## What this is for

[Packing Arena](https://packingarena.pages.dev/) publishes a record packing for each case and a
ledger of who proved it optimal. The mathematical ledger is largely settled by hand; the Lean
ledger is empty, so a formalisation of a settled result is unclaimed work. These results are
contributions to that ledger.

Several of the statements come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), where they sit as
`sorry`-ed conjectures, so a proof here also closes a conjecture there.
