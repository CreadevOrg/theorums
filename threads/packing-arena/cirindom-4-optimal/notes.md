# Four unit circles in a domino need a long side 22/13 + 12*sqrt(3)/13

`cirindom/4`, record `22/13+12*sqrt(3)/13`. Conjectured: the value came from a packing, and the best bound on
file was below it. This proof closes the gap.

## The proof

Same argument as `cirindom/3`. Centres lie in `[1, 2s-1] × [1, s-1]` with `H = s - 2`, pairwise
two apart. Every pair differs by at least `g = √(4 - H²)` in `x`, and `n` reals pairwise `g` apart
inside `[1, 2s-1]` leave `(n-1)g` of room (`finset_span`, induction on the minimum), while the
interval is only `2H + 2` long. So `(4-1)√(4 - H²) ≤ 2H + 2`, which rearranges to
`3²(4 - H²) ≤ (2H+2)²`, and the quadratic gives `H = (12√3-4)/13` and `s = 22/13+12*sqrt(3)/13`.

Attainment: `n` centres alternating between `y = 1` and `y = 1 + H`, spaced `G = (8√3+6)/13`, so that
`G² + H² = 4` and `(4-1)G = 2H + 2` (`cirindom_arrangement`).

## Lean

`Proof.lean`, no `sorry`, axioms `propext, Classical.choice, Quot.sound`. The shared pieces with
`cirindom/3`: `domino_contain_ineqs`, `disk_in_domino`, `two_centres_apart`,
`cirindom_row_bound` (any `n`), `finset_span`, `cirindom_arrangement` (any `n`).
