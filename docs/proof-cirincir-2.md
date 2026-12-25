# Two unit circles need a circle of radius 2

The record for `cirincir/2` gives the value `2` and names no proof. The lower bound on file was
`1.7071`, which came from our own `cirinsqu/2` result carried over to circles by the site, so the
value had never been proved.

## Statement

`cirincir/2`: two unit circles in `Circle R`, the open disk of radius `R`. The least such `R` is
`2`.

## The proof

Two lemmas, and both are needed again for three circles.

**A piece leaves its centre one inside.** If the open disk of radius 1 about `c` lies in
`Circle R`, then `‖c‖ + 1 ≤ R`. The container is open, so this is a limit: the point at distance
`t < 1` from `c` in the radial direction is at `‖c‖ + t` from the origin, hence `‖c‖ + t < R` for
every `t < 1`, hence `‖c‖ + 1 ≤ R`. The case `c = 0` takes any fixed direction.

**Two disjoint disks are two apart.** If the open disks of radius 1 about `c` and `d` are disjoint
then `‖c - d‖ ≥ 2`: the midpoint of a closer pair is strictly inside both.

**Together.** `‖c₀‖ ≤ R - 1` and `‖c₁‖ ≤ R - 1`, and the two centres are 2 apart, so

    2 ≤ ‖c₀ - c₁‖ ≤ ‖c₀‖ + ‖c₁‖ ≤ 2R - 2,

which gives `R ≥ 2`. Conversely two circles with centres at distance exactly 2 fit in the disk of
radius 2, so the bound is attained.

Note that `2` is not the area bound, which for two circles is only `√2`.

## In Lean

`Proof.lean` proves `SquarePacking.cirincir_2_lower_bound`: the value is a lower bound for the
radius, over the set of radii that hold a `Packing 2 (Circle 1) (Circle ·)`.
