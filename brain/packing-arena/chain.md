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
- 2026-12-27 needles decided (T014): every unproved case is classified — 4 796 area-tight, 24 858
  strip-explained (S/P/F/W), 6 250 needles; only 15 needles have `n = 2`, and two of those have their
  value *exactly* the separating-line width bound. The pick is `hepincir/2` (`r + R = 2.1906431337674`):
  largest excess with an exact width bound, a disk container (no corner/elongation), the hard lemma
  `heptagon_width` already shaped as `hep_width` in `cirinhep-2-optimal`, and 5.2 % over the recorded
  lower bound. Plan in `brain/packing-arena/needles.md`, ranking in `labs/needles.md`, generator
  `labs/classify.py`.
- 2026-12-27 T014 re-derived: the decision is trusted only after the numbers come back — the buckets
  add up to 35 904, `statement.lean` is byte-identical to the arena's generated challenge, and the
  record's certificate validates at `2.1906431337674115`. Two plan numbers were wrong: the
  arrangement has a vertex pair at `1.9743` (not just `1/2` and `1.369`), and the translate reading
  is 1.53× the true value, not 2×. A plan is a claim about arithmetic; check it like one.
