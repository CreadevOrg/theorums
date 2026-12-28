# cirinl/2: two unit circles in an L-tromino

The live record (<https://packingarena.pages.dev/data/records/cirinl/2.json>, read 2026-12-27) gives
`2` with `best.trivial: true`; `credits.first_lean_proof` is null.

## The claim

`2` is the least `s` for which `Nonempty (Packing 2 (Circle 1) (LTromino s))` holds; the statement is
`SquarePacking.cirinl_2_optimal` (`statement.lean`). An L-tromino of side `s` here is the square
`[0, 2s]^2` minus the open corner square at `(s, 2s) × (s, 2s)`, without its border.

## What would refute it

Two disjoint unit disks in `LTromino s` with `s < 2`, or a failure of the arrangement at `s = 2`.

## The numbers first (`labs/cirin2-shapes.py`)

```
l-tromino  s=1.90  diam(erode) ~ 0.3502   (corner cap only)
           s=2.00  grid estimate misses the arms: they degenerate to the segments y = 1,
                   x ∈ [1, 3] and x = 1, y ∈ [1, 3], which a grid never hits
           bisected 2.0525 is the 2-D region only, so it is an upper estimate, not the value
```

The exact arrangement check at `s = 2` decides it:

```
l-tromino at s = 2:  centres (1, 1) and (3, 1), distance 2
   (1,1)  inside=True  dist to boundary=1.000000  in erode=True
   (3,1)  inside=True  dist to boundary=1.000000  in erode=True
```

## The argument

The removed corner and the two outer walls are the only witnesses (`pt 0 (c 1)` and `pt (c 0) 0` are
outside, so `c 0, c 1 ≥ 1`). Below `s = 2` no centre is in an arm: a centre with `s ≤ c 0` sees the
point `pt (c 0) s` outside, so `1 ≤ s - c 1` with `1 ≤ c 1`, hence `s ≥ 2`; symmetrically for
`s ≤ c 1`. So for `s < 2` every centre lies in `[1, s]^2`, a square of side `s - 1 < 1`, and two
centres are at most `√2 (s - 1) < √2 < 2` apart. The four diagonal clauses of the cross are not
needed here: the erosion is simply too small a square.

## Lean

`Proof.lean` is the challenge file with `public import Mathlib.Tactic` added, the shared block (the
same as `cirincross-2-optimal/Proof.lean`), and then:

* `ltromino_centre_bound` — `2 ≤ s ∨ (1 ≤ c 0 ∧ c 0 ≤ s ∧ 1 ≤ c 1 ∧ c 1 ≤ s)`;
* `ltromino_two` — `dist x y^2 ≤ 2 (s - 1)^2`, so `s ≥ 2`;
* `disk_pt_subset_l_two` — the disk at `(1, 1)` and at `(3, 1)` is inside `LTromino 2`;
* `cirinl_2_optimal` — the `IsLeast`.

`lake env lean` is clean (no error, no warning), no `sorry`, one theorem.

## State: proved

    #print axioms SquarePacking.cirinl_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge verdict in `receipts/judge.json`. `trivial: true` on the live record, so nothing is submitted
and `submit.status` stays `"not-submitted"`.

Pushed to `staging` as commit `3c78a97` on 2026-12-27; `Proof.lean` and the judge receipt are in the pushed tree, checked from a clean `git clone --depth 1 --branch staging`.

## Re-verified 2026-12-27, rebuilt container

Rebuilt the checker (elan, the arena at the pinned `456059a`, `lake exe cache get`) and re-ran the
whole chain. `labs/cirin2-shapes.py` reproduces the erosion diameter `0.9635` at `s = 1.99` and the
arrangement at `s = 2` (centres `(1, 1)` and `(3, 1)`, clearance `1.000000`). `lake env lean` is
clean, and

    #print axioms SquarePacking.cirinl_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge: accepted, *checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda*.
The live record still says `best.value` `2` with `best.trivial: true` and
`credits.first_lean_proof` null, so nothing is submitted.

Branch `staging`, commit `a2aa75b` (this note is the commit after it).

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinl_2_optimal
    -- 'SquarePacking.cirinl_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinl 2 optimal Proof.lean --value '2' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `0f1601ae28dae10b32f2df6a5f729fd4`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `499d9bc72dc69655f4cd2e9a6e8734f2265eea10d7d987381672cb7cf0042c22`):

    #print axioms SquarePacking.cirinl_2_optimal
    -- 'SquarePacking.cirinl_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinl 2 optimal Proof.lean --value=2 --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
