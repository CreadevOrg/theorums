# cirincross/2: two unit circles in a cross

How small can a cross be and still hold two unit circles? The live record
(<https://packingarena.pages.dev/data/records/cirincross/2.json>, read 2026-12-27) gives `2` and
marks the case `best.trivial: true` (no attribution on Friedman's page, so nothing is credited).
`credits.first_lean_proof` is null, as it is for every case in the arena.

## The claim

`2` is the least `s` for which `Nonempty (Packing 2 (Circle 1) (Cross s))` holds; the statement to
prove is `SquarePacking.cirincross_2_optimal` (`statement.lean`).

## What would refute it

A pair of disjoint unit disks inside `Cross s` with `s < 2`, or a failure of the arrangement at
`s = 2`.

## Why this is not a width argument

The correction in `brain/packing-arena/chain.md` stands: a *single* unit disk already fits a cross of
side `√2` (thread `cirincross-1-optimal`), so widths say nothing here. What binds is that, below
`s = 2`, the two arms are too thin to erode: a centre with `s/2 ≤ |c 0|` has to be one away from both
horizontal walls beside it, which needs `s ≥ 2`.

## The numbers first (`labs/cirin2-shapes.py`)

The rounded erosion `E(s) = {c | dist(c, ∂ Cross s) ≥ 1, c ∈ Cross s}` (the two-piece machine of
`library/sweep.lean`) computed on a grid, as diameter against side:

```
cross   s=1.90  diam ~ 1.1556
        s=1.99  diam ~ 1.7033
        s=2.00  diam ~ 3.9309   (the arms degenerate to the segments y = 0, x ∈ [1, 2] and mirror)
        bisected least side with two centres 2 apart: 1.9998
```

and the candidate arrangement, exactly:

```
cross at s = 2:  centres (1, 0) and (-1, 0), distance 2
   (1,0)   inside=True  dist to boundary=1.000000  in erode=True
   (-1,0)  inside=True  dist to boundary=1.000000  in erode=True
```

## The four diagonal clauses

With `E(s)` the centres, write the four inner corner points `(ε s/2, δ s/2)`, `ε, δ ∈ {1, -1}`. Each
is outside the cross (both `|p 0| = |p 1| = s/2`, so neither is `< s/2`), hence every centre is at
least one from it:

    ∀ ε δ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      1 ≤ (c 0 - ε * (s/2))^2 + (c 1 - δ * (s/2))^2 .

Per centre, reduced to one inequality in `s`:

* `s/2 ≤ |c 0|`: the two points `(c 0, ±s/2)` are outside, so `|c 1 ∓ s/2| ≥ 1`; with `|c 1| < s/2`
  (the cross disjunction, since not `|c 0| < s/2`) these give `s/2 - c 1 ≥ 1` and `c 1 + s/2 ≥ 1`,
  hence **`s ≥ 2`**. Symmetrically for `s/2 ≤ |c 1|`.
* `|c 0| < s/2` and `|c 1| < s/2`: the sign-matched clause gives
  `(s/2 - |c 0|)^2 + (s/2 - |c 1|)^2 ≥ 1`. Both margins are nonnegative, so their sum is at least
  one and **`|c 0| + |c 1| ≤ s - 1`**.

Two centres then force `s ≥ 2`: with `X = |x 0| + |y 0|`, `Y = |x 1| + |y 1|` one has
`X + Y ≤ 2(s - 1)` and `dist x y^2 ≤ X^2 + Y^2 ≤ (X + Y)^2`, so `2 ≤ dist ≤ X + Y ≤ 2(s - 1)`.

## Lean

`Proof.lean` is the challenge file (`python -m packing_verify.lean cirincross 2 optimal`) with
`public import Mathlib.Tactic` added and then:

* `centres_apart`, `disjoint_unit_disks` — put the separation of the two centres and the
  disjointness of two radius-one disks in both directions, from `library/sweep.lean`;
* `mem_of_disk`, `dist_ge_of_not_mem` — the two consequences of `P.inside` used everywhere (the
  centre is in the container, and every outside point is at least one away);
* `cross_corner` — the finite conjunction over the four corner directions;
* `cross_arm_kill`, `cross_arm_kill'` — the arm step, `s ≥ 2` (both are needed: the arm case does
  not know which coordinate is large);
* `cross_middle_finish` — `p ^ 2 + q ^ 2 ≥ 1` with `p, q ≥ 0` gives `p + q ≥ 1`;
* `cross_centre_bound`, `cross_two` — the per-centre dichotomy and the diameter step;
* `disk_pt_subset_cross_two` — the arrangement: the disk at `(±1, 0)` is inside `Cross 2`;
* `cirincross_2_optimal` — the `IsLeast`.

`lake env lean` is clean (no error, no warning), no `sorry`, one theorem.

## State: proved

    #print axioms SquarePacking.cirincross_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge verdict in `receipts/judge.json`. The case is `trivial: true` on the live record, so no credit
is at stake and nothing is submitted: `submit.status` stays `"not-submitted"`.

Pushed to `staging` as commit `3c78a97` on 2026-12-27; `Proof.lean` and the judge receipt are in the pushed tree, checked from a clean `git clone --depth 1 --branch staging`.

## Re-verified 2026-12-27, rebuilt container

Rebuilt the checker (elan, the arena at the pinned `456059a`, `lake exe cache get`) and re-ran the
whole chain. `labs/cirin2-shapes.py` reproduces the erosion diameter `1.7033` at `s = 1.99` and the
arrangement at `s = 2` (centres `(±1, 0)`, clearance `1.000000`). `lake env lean` is clean, and

    #print axioms SquarePacking.cirincross_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

Judge: accepted, *checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda*.
The live record still says `best.value` `2` with `best.trivial: true` and
`credits.first_lean_proof` null, so nothing is submitted.

Branch `staging`, commit `a2aa75b` (this note is the commit after it).

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirincross_2_optimal
    -- 'SquarePacking.cirincross_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirincross 2 optimal Proof.lean --value '2' --no-sandbox --mathlib lean/` at the
pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `70798e1be7b5789bcd025d1cef40a6ff`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `d03e513ef316f06fb259d5f78b7ed88f31b1214bdb33bf40ca2f51cb7e0ba91f`):

    #print axioms SquarePacking.cirincross_2_optimal
    -- 'SquarePacking.cirincross_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirincross 2 optimal Proof.lean --value=2 --no-sandbox --mathlib lean/`
at the pinned judge `456059aa74a010998c5d2f521776c8af2d651a16`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
