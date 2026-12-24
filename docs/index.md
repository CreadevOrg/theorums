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

## What this is for

[Packing Arena](https://packingarena.pages.dev/) publishes a record packing for each case and a
ledger of who proved it optimal. The mathematical ledger is largely settled by hand; the Lean
ledger is empty, so a formalisation of a settled result is unclaimed work. These results are
contributions to that ledger.

Several of the statements come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), where they sit as
`sorry`-ed conjectures, so a proof here also closes a conjecture there.
