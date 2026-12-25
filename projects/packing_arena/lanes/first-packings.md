# The first packings: 178 cases, all taken

Snapshot of the arena records on 25 December 2026: 178 cases had a `credits.lower_bound`, no
certificate and no value, so any valid packing would have been the first one for the case.

**They are all gone.** Rechecked against the live site the same day, with the same request for each
case: every one of the 178 now carries a certificate. The arena's own solver fills packings
continuously, faster than we can build a packer for each shape, so this lane is not ours.

What remains ours is what a solver cannot produce: the Lean proofs. `days` in the plan below.

## What is still worth checking before working a packing case

`python -m tools.theorums submit` refuses with `PT409` when the packing is not smaller than the
record, so a stale snapshot costs one round trip, not a wrong deposit. The value to beat is
`best.value` in `https://packingarena.pages.dev/data/records/<family>/<n>.json`, which is the live
record, not the copy under `data/records` in the checker tarball.
