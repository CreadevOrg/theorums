# cirinhep/1: one unit circle in a heptagon

How small can a regular heptagon be and still hold a unit circle? The live record
(<https://packingarena.pages.dev/data/records/cirinhep/1.json>, read 2026-12-27) gives
`8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)` and marks the case `trivial: true`: the arena has no attribution on Friedman's page for
it, so a proof here earns nothing. This thread is the landing place of the `cirin*/1` lane, not a
deposit worth making; see `tasks/log/2026-12-27.md`.

## The claim

`8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)` is the least `s` for which `Nonempty (Packing 1 (Circle 1) (RegularPolygon 7 s))` holds, as
`claim.value` in `thread.toml` says; `SquarePacking.cirinhep_1_optimal` is the statement to prove.

## What would refute it

It would be refuted by a unit disk inside `RegularPolygon 7 s` with `s` below the record's value; the binding distance is the inradius, which the value gives in `sin(pi/7)` form.

## State

No proof yet: `verify.proofs` is empty and the kind is `theorem`. When `Proof.lean` lands, the kind
becomes `lean-proof` and `.github/workflows/certify-cirinhep-1-optimal.yml` certifies it, stores the certificate in
`receipts/` and deposits it with `PA_KEY`.
