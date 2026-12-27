# cirint/2: two unit circles in a T-tetromino

The live record (<https://packingarena.pages.dev/data/records/cirint/2.json>, read 2026-12-27) gives
`2` with `best.trivial: true`; `credits.first_lean_proof` is null.

## The claim

`2` is the least `s` for which `Nonempty (Packing 2 (Circle 1) (TTetromino s))` holds; the statement
is `SquarePacking.cirint_2_optimal` (`statement.lean`). The T-tetromino is the cross minus its upper
square.

## What would refute it

Two disjoint unit disks in `TTetromino s` with `s < 2`, or a failure of the arrangement at `s = 2`.

## The numbers first (`labs/cirin2-shapes.py`)

```
t-tetromino  s=1.90  diam ~ 0.8255
             s=1.99  diam ~ 1.0220
             s=2.00  diam ~ 3.9309   (only the horizontal bar opens up)
             bisected least side with two centres 2 apart: 1.9998
```

and the arrangement, exactly:

```
t-tetromino at s = 2:  centres (1, 0) and (-1, 0), distance 2
   (1,0)   inside=True  dist to boundary=1.000000  in erode=True
   (-1,0)  inside=True  dist to boundary=1.000000  in erode=True
```

## The argument, and why it is the cross's

`TTetromino s ⊆ Cross s`: the T is the cross cut down by `p 1 < s/2`. A packing in the T is therefore
a packing in the cross of the same side, so the four diagonal clauses of the cross give the bound
`2 ≤ s` without a separate pigeonhole: the inner corners `(±s/2, ±s/2)` are outside the T as well,
all four of them, and the arm step of the cross (`s/2 ≤ |c 0|` forces `s ≥ 2`) is unchanged because
it only uses the points `(c 0, ±s/2)`, both outside the T too. This is the correction in
`brain/packing-arena/chain.md` applied one shape further: the *upper* bound is the new content, the
lower bound is monotonicity.

## Lean

`Proof.lean` is the challenge file with `public import Mathlib.Tactic` added, the shared block plus
the whole cross bound (`cross_corner`, `cross_middle_finish`, `cross_arm_kill`, `cross_arm_kill'`,
`cross_centre_bound`, `cross_two`) from `cirincross-2-optimal/Proof.lean`, and then:

* `disk_pt_subset_cross_two` — the cross arrangement at `s = 2` (used for the T containment);
* `ttetromino_two` — the transfer: `hx.1` is the cross membership, and `q ∉ Cross s` from
  `q ∉ TTetromino s`;
* `disk_pt_subset_t_two` — the disk at `(±1, 0)` is inside `TTetromino 2` (the `p 1 < 1` half comes
  from `|q 1| < 1`);
* `cirint_2_optimal` — the `IsLeast`.

`lake env lean` is clean (no error, no warning), no `sorry`, one theorem.

## State: proved

    #print axioms SquarePacking.cirint_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge verdict in `receipts/judge.json`. `trivial: true` on the live record, so nothing is submitted
and `submit.status` stays `"not-submitted"`.

Pushed to `staging` as commit `3c78a97` on 2026-12-27; `Proof.lean` and the judge receipt are in the pushed tree, checked from a clean `git clone --depth 1 --branch staging`.

## Re-verified 2026-12-27, rebuilt container

Rebuilt the checker (elan, the arena at the pinned `456059a`, `lake exe cache get`) and re-ran the
whole chain. `labs/cirin2-shapes.py` reproduces the erosion diameter `1.0220` at `s = 1.99` and the
arrangement at `s = 2` (centres `(±1, 0)`, clearance `1.000000`). `lake env lean` is clean, and

    #print axioms SquarePacking.cirint_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge: accepted, *checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda*.
The live record still says `best.value` `2` with `best.trivial: true` and
`credits.first_lean_proof` null, so nothing is submitted.

Branch `staging`, commit `a2aa75b` (this note is the commit after it).

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirint_2_optimal
    -- 'SquarePacking.cirint_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirint 2 optimal Proof.lean --value '2' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `bb59cafb1daa4be9eb4d262a1762d8ab`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `49b9d4fab15ea16e40d5aa740c02a3ec1b89845cdaf8c705c8116c704c42a70b`):

    #print axioms SquarePacking.cirint_2_optimal
    -- 'SquarePacking.cirint_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirint 2 optimal Proof.lean --value=2 --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
