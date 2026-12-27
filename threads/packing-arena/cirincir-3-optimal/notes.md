# Three unit circles in a circle need radius 1 + 2/sqrt(3)

The record had the value `1+2/sqrt(3)` and a lower bound on file but no proof of optimality.

The proof is one identity. For three centres `a, b, d`,

    |a-b|^2 + |b-d|^2 + |d-a|^2 = 3(|a|^2 + |b|^2 + |d|^2) - |a+b+d|^2

The left side is at least 12, because the centres are two apart; the right side is at most
`9(R-1)^2`, because each centre is at most `R-1` from the origin. So `(R-1)^2 >= 4/3` and
`R >= 1 + 2/sqrt(3)`. The three centres at angles 0, 120 and 240 degrees at distance `2/sqrt(3)`
from the centre of the container attain equality: their pairwise distances are two, and each is
`2/sqrt(3) + 1` from the origin. So the bound is the value.

The same identity for `k` centres gives `rho >= 1 + 1/(2 sin(pi/k))` when the centres are spread
round the circle; for `k = 4` that is only `1 + 1/sqrt(2)` against the true `1 + sqrt(2)`, so a
fourth circle needs an argument about the angles and not this identity.

## Deposited

Submission 12942, accepted on 26 December 2026: credits.best_proof = CreadevOrg; the record names Graham (1968) as the first proof and keeps our Lean file as the best proof.
