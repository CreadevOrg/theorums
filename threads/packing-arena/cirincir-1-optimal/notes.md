# cirincir/1: one unit circle in a circle

How small can a circle be and still hold a unit circle? The live record
(<https://packingarena.pages.dev/data/records/cirincir/1.json>, read 2026-12-27) gives
`1` and marks the case `trivial: true`: the arena has no attribution on Friedman's page for
it, so a proof here earns nothing. This thread is the landing place of the `cirin*/1` lane, not a
deposit worth making; see `tasks/log/2026-12-27.md`.

## The claim

`1` is the least `s` for which `Nonempty (Packing 1 (Circle 1) (Circle s))` holds, as
`claim.value` in `thread.toml` says; `SquarePacking.cirincir_1_optimal` is the statement to prove.

## What would refute it

It would be refuted by a unit disk inside `Circle s` with `s < 1`: a point at distance 1 from the centre would be outside the container.

## State

No proof yet: `verify.proofs` is empty and the kind is `theorem`. When `Proof.lean` lands, the kind
becomes `lean-proof` and `.github/workflows/certify-cirincir-1-optimal.yml` certifies it, stores the certificate in
`receipts/` and deposits it with `PA_KEY`.
