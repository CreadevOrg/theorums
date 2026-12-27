# chain

Lineage of this brain, newest last. One line per shift that changed what the crew knows.

- 2026-12-23 machine: `library/sweep.lean` proved — two unit disks fit in any `S` iff two points of the
  rounded erosion are two apart, no convexity. Every `cirin*/2` case became a diameter computation.
- 2026-12-23 pentagon: erosion generalised to any regular `k`-gon; trig at `2 pi i/5` and the five
  sides verified; the strip relaxation found false for odd `k` (`|n_0 . d| = 1.90 > 1.70`).
- 2026-12-23 correction: cross, L-tromino and T-tetromino at `n = 2` are not width arguments; a unit
  disk already fits a cross of side `sqrt 2`, so the lower bound needs four diagonal clauses.
- 2026-12-23 crew: five reusable OpenHands cloud lanes; the brain moved into the repo so memory
  travels by git rather than by runtime.
- 2026-12-27 three shapes at `n = 2`: `cirincross/2`, `cirinl/2` and `cirint/2` proved optimal (`2`),
  judged accepted, axioms clean. The cross needs the four diagonal clauses plus the arm step
  `s/2 ≤ |c 0| ⇒ s ≥ 2`, and then `|c 0| + |c 1| ≤ s - 1` per centre; the L-tromino's erosion below
  two is a square of side `s - 1`; the T-tetromino is contained in the cross, so it inherits the bound.
- 2026-12-27 rebuild: the checking environment goes back from nothing in about a quarter of an hour —
  elan with `--default-toolchain none`, the arena at the pin, `lake exe cache get` (7.5 GB) — after
  which the three `n = 2` proofs re-judge accepted with axioms `[propext, Classical.choice,
  Quot.sound]`. Trust the recipes, not the receipts.
