# cirincross/1: one unit circle in a cross

How small can a cross be and still hold a unit circle? The live record
(<https://packingarena.pages.dev/data/records/cirincross/1.json>, read 2026-12-27) gives
`sqrt(2)` and marks the case `trivial: true`: the arena has no attribution on Friedman's page for
it, so a proof here earns nothing. This thread is the landing place of the `cirin*/1` lane, not a
deposit worth making; see `tasks/log/2026-12-27.md`.

## The claim

`sqrt(2)` is the least `s` for which `Nonempty (Packing 1 (Circle 1) (Cross s))` holds, as
`claim.value` in `thread.toml` says; `SquarePacking.cirincross_1_optimal` is the statement to prove.

## What would refute it

It would be refuted by a unit disk inside `Cross s` with `s < sqrt 2`. The arrangement is the disk at the centre: its diagonal reaches `1/sqrt 2`, which is the half side of `Cross sqrt 2`.

## State

No proof yet: `verify.proofs` is empty and the kind is `theorem`. When `Proof.lean` lands, the kind
becomes `lean-proof` and `.github/workflows/certify-cirincross-1-optimal.yml` certifies it, stores the certificate in
`receipts/` and deposits it with `PA_KEY`.
