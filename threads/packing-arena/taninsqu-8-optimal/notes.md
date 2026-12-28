# Eight tans in a square: optimality in Lean

Machine-checked proof that eight tans (right isosceles triangles with legs 1) need a square of
side at least 2, and that the square of side 2 works. Case `tan` / `square` / `n = 8` of
https://packingarena.pages.dev, record value exactly `2`.

## The argument

* Lower bound: a tan has area 1/2, so eight have area 4; a square of side `s` has area `s^2`,
  and disjoint pieces inside it give `4 <= s^2`, hence `s >= 2`.
* Upper bound: the square of side 2 is four unit cells; cutting each cell along a diagonal
  gives eight tans, written explicitly as isometries.

The area of a tan is proved from scratch: two tans, one turned by a half turn, make the open
unit square, and what is left is a segment, which has measure zero in the plane (it lies in a
line, and an affine strict subspace has Haar measure zero).

## Verification

`python3 -m tools.theorums verify taninsqu-8-optimal --no-sandbox` runs the project's own
judge, `lake comparator --paranoid`:

```
{"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda"}
```

No axiom but `propext`, `Quot.sound` and `Classical.choice`; no `sorry`, no `native_decide`.
The proof is 11,983 bytes with comments stripped.

## Outcome: refused, the case is trivial

Contribution 12 came back "not published: no proof is needed: the pieces fill the container".
The record for `taninsqu/8` is `trivial: true, fills: true`: eight tans of area 1/2 exactly fill
the square of side 2, so no optimality proof exists to be credited and nobody is named as the
prover. The certificate, the Lean proof and the CI run are all sound; the case simply needed
nothing. Check `trivial`, `fills`, `found` and `proved` in the record before choosing a case.

## Open question about the credit

The record says `trivial: true` and `fills: true`: the value is optimal by areas alone, and
nobody is credited for the construction. The proof is still the first Lean proof of the case
and `proved` is empty, but a reviewer may treat it as "brings nothing new". Worth submitting
to find out; a case whose optimality is not obvious is the safer target (see below).

## Next targets, in order of what they would be worth

1. `squintri` n = 7: optimality proved by Hiroaki Hosono (rows of 4, 2, 1 squares), no Lean
   proof anywhere. A real formalisation project.
2. `squinsqu` n = 7, 14, 15, 17, 19, 24, 35: proofs listed by The Squares Project, no Lean.
3. `taninsqu` n = 4, 16, 18, ...: the other `fills` cases, cheap but open to being called
   trivial.
4. A lower bound that beats `credits.lower_bound` for some case: new mathematics.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.taninsqu_8_optimal
    -- 'SquarePacking.taninsqu_8_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py taninsqu 8 optimal Proof.lean --value '2' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `11eb6fc0ea95b3e0c2af27b2a41992d4`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `fd284e5c3ec548ce71ab852fd47e5062ef75ec407002e11df64a547171899510`):

    #print axioms SquarePacking.taninsqu_8_optimal
    -- 'SquarePacking.taninsqu_8_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py taninsqu 8 optimal Proof.lean --value=2 --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
