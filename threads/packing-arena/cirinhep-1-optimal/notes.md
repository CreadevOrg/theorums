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

## The argument

`RegularPolygon k s` is the intersection of the `k` open half-planes `n_i · x < r` with
`n_i = (cos 2πi/k, sin 2πi/k)` and `r = s / (2 tan (π/k))`, the inradius. So the inradius of the
heptagon of side `s` is `r`, and a unit circle needs `r ≥ 1`, i.e. `s ≥ 2 tan(π/7)`.

*Achievable.* For `s = 2 tan(π/7)` the inradius is exactly `1`, and the unit disk at the origin is in
the polygon: `n_i · p ≤ ‖p‖ < 1` by Cauchy–Schwarz, since `n_i` is a unit vector.

*The bound.* Erosion: a centre `c` of a packed circle satisfies `n_i · c + 1 ≤ r` for every one of the
seven sides (evaluate the disk at `c + t n_i` and let `t → 1`). Summing the seven inequalities, and
`∑ n_i = 0` over the seven directions, gives `7 ≤ 7 r`, so `r ≥ 1`. The sum is the only non-trivial
piece: `2 sin(π/7) ∑_i cos(2πi/7)` telescopes to `sin(13π/7) - sin(-π/7) = -sin(π/7) + sin(π/7) = 0`,
and `2 sin(π/7) ∑_i sin(2πi/7)` telescopes to `cos(-π/7) - cos(13π/7) = 0`.

*The closed form.* `cos(3π/7) = -cos(4π/7)` gives `8c^4 + 4c^3 - 8c^2 - 3c + 1 = 0`, which factors as
`(c + 1)(8c^3 - 4c^2 - 4c + 1)`, and `c = cos(π/7) > 0`. The arena's expression is
`8 s (1 + c - 2 c^2) = 2s/c` exactly when `4c + 4c^2 - 8c^3 = 1`, which is that cubic.

## Lean

`Proof.lean` is the challenge file plus `Mathlib.Tactic`, the shared block, then

* `cos_seven_poly`, `hep_value`: the cubic and the closed form;
* `polygon_erode`: the inward half of the erosion, `n_i · c + 1 ≤ r`, for any `k` — the lemma that
  `threads/packing-arena/cirinpen-2-optimal/progress.lean` states for an embedding, restated for the
  hypothesis `∀ v, ‖v‖ < 1 → c + v ∈ RegularPolygon k s` so a packing feeds it directly;
* `sum_cos_seven`, `sum_sin_seven`: the two telescoping sums, with `Finset.sum_range_sub`;
* `dot_lt_one`, `circle_subset_hep`: the arrangement;
* `hep_lower`: the bound — sum the seven eroded inequalities and divide by `2 tan(π/7) > 0`;
* `cirinhep_1_optimal`: the `IsLeast`.

`statement.lean` is the challenge file as generated (`python -m packing_verify.lean cirinhep 1
optimal`), which is where the long closed form of the value comes from.

## What a heptagon costs that a hexagon did not

The even polygons come with opposite pairs of normals, so a bound follows from two sides at a time.
An odd one does not, and the seven constraints are one-sided: the sum identity `∑ n_i = 0` is what
replaces the pair. For the pentagon (`cirinpen/2`) the same identity is not enough — its two centres
need the support function — but for a *single* circle one side is all the geometry there is, and the
identity is exactly enough.

## State: proved

`Proof.lean` is the challenge file with `Mathlib.Tactic` and its lemmas: `kind = "lean-proof"`,
`verify.proofs = ["Proof.lean"]`, `status = "verified"`, verdict in `receipts/judge.json`.

Verified 2026-12-27 against the judge's `main` `456059aa74a010998c5d2f521776c8af2d651a16` — the
workflow's floor pin `b7dd06b055525e47f21297b41372210d041c6c44` is an ancestor of it: `lake env lean`
clean, no `sorry`, no `native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`,
and `python tools/judge_lean.py cirinhep 1 optimal Proof.lean` accepts — *checked by Lean default, Lean
paranoid, con-leche, con-ron, lean4lean, nanoda*.

The case is `trivial: true` on the live record, so no credit is at stake: `submit.status` is left at
`not-submitted`, and whether to deposit at all is the row owner's decision.

Landing this file on `staging` started `.github/workflows/certify-<id>.yml`: `judge-pin` passed, and
the `certify` job runs the reusable `certify.yml` at its `main` — a GitHub attestation of the same
statement `receipts/judge.json` records. `CreadevOrg/theorums` is a user-owned public repository, so
the `personal-account` gate of `certify.yml` passes; nothing is claimed here about a certificate that
does not exist yet.

## T013: the deposit path, dry run (2026-12-27)

No proof changed; this is the deposit verdict for the thread, recorded where the proof lives.

* **Record.** `cirinhep/1` is `best.trivial: true` with no `fills`, so `python3 -m tools.deposit cirinhep-1-optimal`
  refuses it: *best.trivial: an obvious construction, and nobody is credited for it; a proof of the
  value earns nothing*. The arena's own `check_contribution` accepts the payload and
  `merge_contribution` would publish it, so the refusal is this repository's rule and the only
  reason nothing is sent.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; the receipt's axiom list is `[propext, Classical.choice, Quot.sound]`
  for `#print axioms SquarePacking.cirinhep_1_optimal`. Not re-run in this session, which had neither toolchain nor Mathlib and
  changed no proof.
* **Certificate.** `receipts/cirinhep-1-optimal.certificate.json` pins `Proof.lean` in CreadevOrg/theorums 7962e9b03bb6, sha256 `fff8afddab22…`.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5 `c75c572c6dd728897cac0e8d881b0b09`), the
  theorem exactly once, `grep -c sorry` = 0.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinhep_1_optimal
    -- 'SquarePacking.cirinhep_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinhep 1 optimal Proof.lean --value '8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `c75c572c6dd728897cac0e8d881b0b09`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `fff8afddab2291aaf83662b85b5ad0aa29a4ce60b401ba658184955527a9e4c0`):

    #print axioms SquarePacking.cirinhep_1_optimal
    -- 'SquarePacking.cirinhep_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinhep 1 optimal Proof.lean --value='8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)' --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
