# Six unit circles in a domino need a long side 54/29 + 20*sqrt(7)/29

`cirindom/6`, record `54/29+20*sqrt(7)/29`. Conjectured: the value came from a packing, and the best bound on
file was below it. This proof closes the gap.

## The proof

Same argument as `cirindom/3`. Centres lie in `[1, 2s-1] × [1, s-1]` with `H = s - 2`, pairwise
two apart. Every pair differs by at least `g = √(4 - H²)` in `x`, and `n` reals pairwise `g` apart
inside `[1, 2s-1]` leave `(n-1)g` of room (`finset_span`, induction on the minimum), while the
interval is only `2H + 2` long. So `(6-1)√(4 - H²) ≤ 2H + 2`, which rearranges to
`5²(4 - H²) ≤ (2H+2)²`, and the quadratic gives `H = (20√7-4)/29` and `s = 54/29+20*sqrt(7)/29`.

Attainment: `n` centres alternating between `y = 1` and `y = 1 + H`, spaced `G = (8√7+10)/29`, so that
`G² + H² = 4` and `(6-1)G = 2H + 2` (`cirindom_arrangement`).

## Lean

`Proof.lean`, no `sorry`, axioms `propext, Classical.choice, Quot.sound`. The shared pieces with
`cirindom/3`: `domino_contain_ineqs`, `disk_in_domino`, `two_centres_apart`,
`cirindom_row_bound` (any `n`), `finset_span`, `cirindom_arrangement` (any `n`).
