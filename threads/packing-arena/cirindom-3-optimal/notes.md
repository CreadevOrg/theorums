# Three unit circles in a domino need a long side 3/2 + √7/2

`cirindom/3`, record `3/2+sqrt(7)/2`. The record was **conjectured**: the value came from a
packing, and the best lower bound on file was `2.664100588675` (Graham, 1963). The proof below
closes the gap, so the record is now proved optimal.

## The proof

The centres of three unit circles in a domino of long side `s` lie in `[1, 2s-1] × [1, s-1]`, and
two centres are at least two apart. Write `H = s - 2`, the height of the strip, and `g = √(4 - H²)`.

* Two centres whose `y` coordinates differ by at most `H` differ by at least `g` in `x`, or their
  distance would be below two.
* Three reals pairwise `g` apart have two at least `2g` apart (the middle element is between the
  other two), and no two `x` coordinates are more than `2H + 2` apart.
* So `2√(4 - H²) ≤ 2H + 2`, i.e. `2H² + 2H - 3 ≥ 0`, i.e. `H ≥ (√7 - 1)/2`, i.e.
  `s ≥ 3/2 + √7/2`.

Attainment: centres at `(1, 1)`, `(1 + G, 1 + H)` and `(1 + 2G, 1)` with `H = (√7-1)/2` and
`G = (√7+1)/2 = H + 1`; then `G² + H² = 4` gives equalities of two, and the last centre sits on
`x = 2s - 1` and `y = s - 1`.

## Lean

`Proof.lean`, no `sorry`, axioms `propext, Classical.choice, Quot.sound`:

* `domino_contain_ineqs`: containment forces `1 ≤ c 0`, `c 0 ≤ 2s - 1`, `1 ≤ c 1`, `c 1 ≤ s - 1`,
  by pushing the centre past a side.
* `disk_in_domino`: the converse, so the arrangement is checked once.
* `two_centres_apart`: disjoint open disks put the centres two apart (through the midpoint).
* `two_apart3`: the one-dimensional case split on the middle of three reals.
* `cirindom_3_lower_bound`, `cirindom_3_optimal`: the bound and the arrangement.

Verified with `lake env lean Proof.lean`: 0 errors, 0 sorries.
