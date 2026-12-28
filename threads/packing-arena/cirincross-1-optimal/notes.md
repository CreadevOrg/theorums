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

## The argument

`Cross s = {|x| < 3s/2, |y| < 3s/2, (|x| < s/2 or |y| < s/2)}` is five open squares of side `s`.
Its inradius is `s/√2`, attained at the origin: the four inner corners `(±s/2, ±s/2)` are outside the
cross and the origin is `s/√2` from each of them and `3s/2` from the outer border.

*Achievable.* For `s ≥ √2` the unit disk at the origin is in `Cross s`: `|p| < 1 < 3s/2`, and
`p 0 ^ 2 + p 1 ^ 2 < 1` leaves one of `|p 0|, |p 1|` below `1/√2 ≤ s/2`.

*The bound.* A centre `c` is in the cross, and every point outside it is at distance at least one from
`c`. Three cases:

* both `|c 0| < s/2` and `|c 1| < s/2`: the inner corner in the quadrant of `c` is at least one away,
  so `(s/2 - |c 0|)^2 + (s/2 - |c 1|)^2 ≥ 1`, and both squares are at most `s^2/4`: `s^2 ≥ 2`;
* `s/2 ≤ |c 1|` (the arm case, so `|c 0| < s/2` by the arm condition of the cross): both `(±s/2, c 1)`
  are outside, so `2 c 0^2 + s^2/2 ≥ 2` while `c 0^2 < s^2/4`: `s^2 ≥ 2`;
* the mirror case, `s/2 ≤ |c 0|`.

## Lean

`Proof.lean` is the challenge file (`python -m packing_verify.lean cirincross 1 optimal`) with one
extra import (`Mathlib.Tactic`), a shared block of lemmas, and then

* `mem_of_disk`, `dist_ge_of_not_mem`: the two consequences of `P.inside` used everywhere — the
  centre is in the container, and every point outside is at least one from it;
* `circle_subset_cross`: the arrangement;
* `cross_lower`: the bound, with `sq_shift_le` / `sq_shift_le_neg` for the sign-matched corner;
* `cirincross_1_optimal`: the `IsLeast`.

`statement.lean` is the challenge file as generated, for reference.

## State: proved

`Proof.lean` is the challenge file with `Mathlib.Tactic` and its lemmas: `kind = "lean-proof"`,
`verify.proofs = ["Proof.lean"]`, `status = "verified"`, verdict in `receipts/judge.json`.

Verified 2026-12-27 against the judge's `main` `456059aa74a010998c5d2f521776c8af2d651a16` — the
workflow's floor pin `b7dd06b055525e47f21297b41372210d041c6c44` is an ancestor of it: `lake env lean`
clean, no `sorry`, no `native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`,
and `python tools/judge_lean.py cirincross 1 optimal Proof.lean` accepts — *checked by Lean default, Lean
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

* **Record.** `cirincross/1` is `best.trivial: true` with no `fills`, so `python3 -m tools.deposit cirincross-1-optimal`
  refuses it: *best.trivial: an obvious construction, and nobody is credited for it; a proof of the
  value earns nothing*. The arena's own `check_contribution` accepts the payload and
  `merge_contribution` would publish it, so the refusal is this repository's rule and the only
  reason nothing is sent.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; the receipt's axiom list is `[propext, Classical.choice, Quot.sound]`
  for `#print axioms SquarePacking.cirincross_1_optimal`. Not re-run in this session, which had neither toolchain nor Mathlib and
  changed no proof.
* **Certificate.** `receipts/cirincross-1-optimal.certificate.json` pins `Proof.lean` in CreadevOrg/theorums 7962e9b03bb6, sha256 `d829ff3507eb…`.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5 `cc44dc3651c683c15cb9f8f8be2f8265`), the
  theorem exactly once, `grep -c sorry` = 0.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirincross_1_optimal
    -- 'SquarePacking.cirincross_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirincross 1 optimal Proof.lean --value 'sqrt(2)' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `cc44dc3651c683c15cb9f8f8be2f8265`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `d829ff3507ebd929d95335aad2a3baf4984e49435f780a89ba375f3ced606edd`):

    #print axioms SquarePacking.cirincross_1_optimal
    -- 'SquarePacking.cirincross_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirincross 1 optimal Proof.lean --value='sqrt(2)' --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
