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

## The argument

`LTromino s = {0 < x < 2s, 0 < y < 2s, (x < s or y < s)}`: three open squares of side `s`, the one at
`[s, 2s]^2` missing. Its inradius is `s (2 - √2)`, at `(s - t, s - t)` with `t = s/(1 + √2)`: that
point is `t√2` from the re-entrant corner `(s, s)` and `s - t` from both legs, and the two agree at
`t = s/(1+√2)`. Hence a unit circle needs `s = 1/(2 - √2) = (2 + √2)/2`, and for that `s` the
distance to `(s, s)` is `√2 (s-1) = 1`.

*Achievable.* The unit disk at `(1, 1)`. A point `q` of it has `|q 0 - 1| < 1` and `|q 1 - 1| < 1`,
so `0 < q 0, q 1 < 2 ≤ 2s`; and `q 0 ≥ s` and `q 1 ≥ s` would give `(q 0 - 1)^2 + (q 1 - 1)^2 ≥ 1`,
contradicting `dist q (1,1) < 1`, since `s - 1 = √2/2`. So one of `q 0 < s`, `q 1 < s` holds.

*The bound.* Let `c` be a centre. The points `(0, c 1)` and `(c 0, 0)` are outside the L (the L is
open), so `c 0 ≥ 1` and `c 1 ≥ 1`. The corner `(s, s)` is outside, so
`(c 0 - s)^2 + (c 1 - s)^2 ≥ 1`.

* if `c 0 < s` and `c 1 < s`, both squares are at most `(s - 1)^2`, so `2 (s-1)^2 ≥ 1` and
  `s ≥ 1 + √2/2`;
* if `s ≤ c 0`, the point `(c 0, s)` is outside, so `|c 1 - s| ≥ 1`; the arm condition of the L
  forces `c 1 < s`, hence `c 1 ≤ s - 1` and `s ≥ 2`, which is stronger;
* if `s ≤ c 1`, symmetrically the point `(s, c 1)` is outside and `c 0 ≤ s - 1`, so `s ≥ 2`.

## Lean

`Proof.lean` is the challenge file plus `Mathlib.Tactic`, the shared block of lemmas, then
`disk_inside_ltromino` (the arrangement), `ltromino_lower` (the bound, with `sqrt_half_le` for
`√2/2 ≤ s - 1`) and the `IsLeast`. `statement.lean` is the challenge file as generated.

## State: proved

`Proof.lean` is the challenge file with `Mathlib.Tactic` and its lemmas: `kind = "lean-proof"`,
`verify.proofs = ["Proof.lean"]`, `status = "verified"`, verdict in `receipts/judge.json`.

Verified 2026-12-27 against the judge's `main` `456059aa74a010998c5d2f521776c8af2d651a16` — the
workflow's floor pin `b7dd06b055525e47f21297b41372210d041c6c44` is an ancestor of it: `lake env lean`
clean, no `sorry`, no `native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`,
and `python tools/judge_lean.py cirinl 1 optimal Proof.lean` accepts — *checked by Lean default, Lean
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

* **Record.** `cirinl/1` is `best.trivial: true` with no `fills`, so `python3 -m tools.deposit cirinl-1-optimal`
  refuses it: *best.trivial: an obvious construction, and nobody is credited for it; a proof of the
  value earns nothing*. The arena's own `check_contribution` accepts the payload and
  `merge_contribution` would publish it, so the refusal is this repository's rule and the only
  reason nothing is sent.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; the receipt's axiom list is `[propext, Classical.choice, Quot.sound]`
  for `#print axioms SquarePacking.cirinl_1_optimal`. Not re-run in this session, which had neither toolchain nor Mathlib and
  changed no proof.
* **Certificate.** `receipts/cirinl-1-optimal.certificate.json` pins `Proof.lean` in CreadevOrg/theorums 7962e9b03bb6, sha256 `b8ef51ec33d8…`.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5 `9839bb35c59dca3d0066ec4a953cf02d`), the
  theorem exactly once, `grep -c sorry` = 0.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinl_1_optimal
    -- 'SquarePacking.cirinl_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinl 1 optimal Proof.lean --value '(2+sqrt(2))/2' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `9839bb35c59dca3d0066ec4a953cf02d`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `b8ef51ec33d869c4de72996a1edafa47d1beee6e58871dc61ae35f8dcb154c6c`):

    #print axioms SquarePacking.cirinl_1_optimal
    -- 'SquarePacking.cirinl_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinl 1 optimal Proof.lean --value='(2+sqrt(2))/2' --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
