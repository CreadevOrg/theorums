# cirint/1: one unit circle in a t tetromino

How small can a T-tetromino be and still hold a unit circle? The live record
(<https://packingarena.pages.dev/data/records/cirint/1.json>, read 2026-12-27) gives
`8/5` and marks the case `trivial: true`: the arena has no attribution on Friedman's page for
it, so a proof here earns nothing. This thread is the landing place of the `cirin*/1` lane, not a
deposit worth making; see `tasks/log/2026-12-27.md`.

## The claim

`8/5` is the least `s` for which `Nonempty (Packing 1 (Circle 1) (TTetromino s))` holds, as
`claim.value` in `thread.toml` says; `SquarePacking.cirint_1_optimal` is the statement to prove.

## What would refute it

It would be refuted by a unit disk inside `TTetromino s` with `s < 8/5`.

## The argument

`TTetromino s = Cross s ∩ {y < s/2} = {|x| < 3s/2, |y| < 3s/2, (|x| < s/2 or |y| < s/2), y < s/2}`:
the cross of side `s` with its top square removed, so a stem of width `s` going down and two arms of
height `s`. Its inradius is `5s/8`, at `(0, -s/8)`: that point is `5s/8` from the roof `y = s/2` and
`5s/8` from the two inner corners `(±s/2, -s/2)` of the stem, the two constraints agreeing there.

*Achievable.* The unit disk at `(0, -s/8)` for `s = 8/5`. A point `q` with `dist q (0,-s/8) < 1` has
`|q 1 + s/8| < 1`, so `q 1 < 1 - s/8 = s/2` and `-3s/2 < q 1 < 3s/2`; `|q 0| < 1 < 3s/2`. The arm
condition is the delicate one: if both `|q 0| ≥ s/2` and `|q 1| ≥ s/2` then
`(q 0 - 0)^2 + (q 1 + s/8)^2 ≥ s^2/4 + 9s^2/64 = 25s^2/64 ≥ 1` for `s ≥ 8/5`, contradicting
`dist < 1`.

*The bound.* Let `c` be a centre of a packed circle; it is in the T, and every outside point is at
least one away. The roof `y = s/2` gives `|c 1 - s/2| ≥ 1`, so `c 1 ≤ s/2 - 1` (as `c 1 < s/2`); the
floor `y = -3s/2` gives `c 1 ≥ -3s/2 + 1`; the walls `x = ±3s/2` give `|c 0| ≤ 3s/2 - 1`. The two
inner corners `(±s/2, -s/2)` are outside, so for the sign `σ` of `c 0`

```
1 ≤ (c 0 - σ s/2)^2 + (c 1 + s/2)^2 ≤ (s/2)^2 + (s - 1)^2,
```

the second step because `|c 0 - σ s/2| ≤ s/2` and `|c 1 + s/2| ≤ s - 1` (and `s ≤ 2`). Hence
`1 ≤ 5s^2/4 - 2s + 1`, that is `s (5s/4 - 2) ≥ 0` with `s > 0`, so `s ≥ 8/5`.

## Lean

`Proof.lean` is the challenge file plus `Mathlib.Tactic`, the shared block, then
`disk_inside_ttetromino` (the arrangement), `eight_fifths_of_ineq` (`1 ≤ (s/2)^2 + (s-1)^2` gives
`s ≥ 8/5`), `ttetromino_lower` (the bound) and the `IsLeast`. `statement.lean` is the challenge file
as generated.

## State: proved

`Proof.lean` is the challenge file with `Mathlib.Tactic` and its lemmas: `kind = "lean-proof"`,
`verify.proofs = ["Proof.lean"]`, `status = "verified"`, verdict in `receipts/judge.json`.

Verified 2026-12-27 against the judge's `main` `456059aa74a010998c5d2f521776c8af2d651a16` — the
workflow's floor pin `b7dd06b055525e47f21297b41372210d041c6c44` is an ancestor of it: `lake env lean`
clean, no `sorry`, no `native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`,
and `python tools/judge_lean.py cirint 1 optimal Proof.lean` accepts — *checked by Lean default, Lean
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

* **Record.** `cirint/1` is `best.trivial: true` with no `fills`, so `python3 -m tools.deposit cirint-1-optimal`
  refuses it: *best.trivial: an obvious construction, and nobody is credited for it; a proof of the
  value earns nothing*. The arena's own `check_contribution` accepts the payload and
  `merge_contribution` would publish it, so the refusal is this repository's rule and the only
  reason nothing is sent.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; the receipt's axiom list is `[propext, Classical.choice, Quot.sound]`
  for `#print axioms SquarePacking.cirint_1_optimal`. Not re-run in this session, which had neither toolchain nor Mathlib and
  changed no proof.
* **Certificate.** `receipts/cirint-1-optimal.certificate.json` pins `Proof.lean` in CreadevOrg/theorums 7962e9b03bb6, sha256 `6efd56221d16…`.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5 `686f99ed7b6be809474065a5712087f0`), the
  theorem exactly once, `grep -c sorry` = 0.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirint_1_optimal
    -- 'SquarePacking.cirint_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirint 1 optimal Proof.lean --value '8/5' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `686f99ed7b6be809474065a5712087f0`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `6efd56221d167cbec0fd32905470768fe9e5370f2e0bb424c13303bfb3e6c9f2`):

    #print axioms SquarePacking.cirint_1_optimal
    -- 'SquarePacking.cirint_1_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirint 1 optimal Proof.lean --value=8/5 --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
