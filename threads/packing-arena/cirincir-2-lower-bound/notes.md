# Two unit circles need a circle of radius 2

The record had the value 2 and no proof. Two centres are two apart, and a piece inside a circle
leaves its centre one inside: `c0 + 1 <= R` and `c1 + 1 <= R`, so `2 <= |c0| + |c1| <= 2R - 2`.

`centre_far_from_border` is the only delicate step: the container is open, so the point at
distance `t < 1` from the centre in the radial direction is at `|c| + t < R` from the origin, and
taking `t` up to one gives `|c| + 1 <= R`. The bound 2 is not the area bound (sqrt 2), so it stands
on its own; the site credits a lower bound only above the one on file, which was 1.7071 from
`cirinsqu/2`.

## Deposited

Submission 4517, `verified` on 25 December 2026, minutes after sending.
