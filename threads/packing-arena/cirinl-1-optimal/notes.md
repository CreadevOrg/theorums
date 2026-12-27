# cirinl/1: one unit circle in a l tromino

How small can an L-tromino be and still hold a unit circle? The live record
(<https://packingarena.pages.dev/data/records/cirinl/1.json>, read 2026-12-27) gives
`(2+sqrt(2))/2` and marks the case `trivial: true`: the arena has no attribution on Friedman's page for
it, so a proof here earns nothing. This thread is the landing place of the `cirin*/1` lane, not a
deposit worth making; see `tasks/log/2026-12-27.md`.

## The claim

`(2+sqrt(2))/2` is the least `s` for which `Nonempty (Packing 1 (Circle 1) (LTromino s))` holds, as
`claim.value` in `thread.toml` says; `SquarePacking.cirinl_1_optimal` is the statement to prove.

## What would refute it

It would be refuted by a unit disk inside `LTromino s` with `s < (2+sqrt 2)/2`.

## State

No proof yet: `verify.proofs` is empty and the kind is `theorem`. When `Proof.lean` lands, the kind
becomes `lean-proof` and `.github/workflows/certify-cirinl-1-optimal.yml` certifies it, stores the certificate in
`receipts/` and deposits it with `PA_KEY`.
