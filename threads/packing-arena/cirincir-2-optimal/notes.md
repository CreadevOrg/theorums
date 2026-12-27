# Two unit circles in a circle need radius 2

The record had the value 2 with only a lower bound on file. Two centres are two apart, and each
centre is one inside the container, so

    2 <= |c0 - c1| <= |c0| + |c1| <= 2(R - 1)

and `R >= 2`. The arrangement of the two centres at `(1, 0)` and `(-1, 0)` inside the circle of
radius 2 meets the bound, so 2 is the value.

`free_radius` is the step that needs the container to be open: a point at distance `t < 1` from the
centre `c` along a vector of length `t` is at `|c| + t` from the origin, so `|c| + 1 <= R`.

## Deposited

Submission 12943, accepted on 26 December 2026: credentials.best_proof = CreadevOrg; the record now names Graham (1968) as the first proof and keeps our Lean file as the best proof.
