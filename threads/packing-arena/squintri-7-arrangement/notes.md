# Seven squares in an equilateral triangle: the construction, in Lean

Case `square` / `triangle` / `n = 7` of https://packingarena.pages.dev, record value
`4 + 2/√3` (exactly), proved optimal by Hiroaki Hosono in October 2026. This thread proves the
**upper half**: seven unit squares fit in the triangle of that side. The lower half is not
proved anywhere in Lean, and it is not a paper argument (see below).

## What is proved

`SquarePacking.squintri_7_arrangement`:

```lean
Nonempty (Packing 7 (Square 1) (RegularPolygon 3 (4 + 2 / √3)))
```

`RegularPolygon 3 side` is the checker's equilateral triangle of side `side`, the intersection
of three half-planes at distance `side / (2 tan (π/3)) = side / (2√3)` from the origin, with
outward normals at angles 0, 2π/3 and 4π/3. In those coordinates the triangle has a vertical
side on the right at `x = R` and its apex to the left, where `R = (1 + 2√3)/3`.

The construction is the published rows of 4, 2 and 1 squares, turned a quarter turn: a column
of four squares against the vertical side, a column of two beside them, one square in the last
column. Written as seven translations:

```
(R-1, -2) (R-1, -1) (R-1, 0) (R-1, 1)   four against the side
(R-2, -1) (R-2, 0)                       two in the next column
(R-3, -1/2)                              one in the last
```

The four squares of the first column have their far corners exactly on the two slanted sides:
`(3R - 1)/√3 = 2`. Nothing needs to be rounded, and the proof is by the corner bounds, since
the triangle is an intersection of half-planes and a square is a product of intervals.

## What is missing

The optimality claim `squintri_7_optimal` needs a lower bound: no triangle smaller than
`4 + 2/√3` holds seven unit squares. Erich Friedman's page, which is the source of the record,
says "Proved by Hiroaki Hosono in October 2026", and MinMax Arena's page describes the same
work as a **computer-assisted proof** whose Python checkers they replayed. There is no paper
argument to port.

So the lower bound is one of:

1. Reconstruct a human-checkable argument for n = 7 in particular. Unknown, possibly possible,
   since 7 is small: a structural statement about how the rows must be arranged, plus a case
   analysis over how squares can meet the three sides.
2. Formalise a computer-assisted search: interval arithmetic over the (finite) combinatorics
   of which sides each square can touch, exhaustion checked by `decide` or by reflection.
   This is the shape of Hosono's proof and is honest to formalise, but it is a project.
3. Prove `lower_bound` for a side that is *not* the record value: much easier in general
   because the bound need not be tight, and still worth a credit (`credits.lower_bound`).

Nothing here is submittable on its own: a contribution is a proof of `optimality` or of a
`lower_bound`, and this thread is neither. It is the half that any optimality proof needs, and
it is done and judged.

## Verification

```
python3 -m tools.theorums verify squintri-7-arrangement --no-sandbox
{"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda"}
```

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.squintri_7_arrangement
    -- 'SquarePacking.squintri_7_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py squintri 7 arrangement Proof.lean --value '4+2/sqrt(3)' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `b7cccaf14a6651b3876b62d6b47f2f02`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `9235412418464ec2171731382d5627ea217f0b41e3dccaf60426900c3de411e3`):

    #print axioms SquarePacking.squintri_7_arrangement
    -- 'SquarePacking.squintri_7_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py squintri 7 arrangement Proof.lean --value='4+2/sqrt(3)' --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
