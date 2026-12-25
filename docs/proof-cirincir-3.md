# Three unit circles need a circle of radius 1 + 2/√3

The record for `cirincir/3` gives the value `1 + 2/√3` and names no proof. The lower bound on file
was `2.12196`, from a MinMax Arena proof about three disks in a pentagon and an octagon, so the
value had never been proved either.

## Statement

`cirincir/3`: three unit circles in `Circle R`, the open disk of radius `R`. The least such `R` is
`1 + 2/√3`.

## The proof

Each piece leaves its centre one inside the container, so `‖cᵢ‖ ≤ R - 1` for the three centres, and
any two centres are at least 2 apart. One identity finishes it. For any three points `a`, `b`, `d`
in a plane,

    ‖a-b‖² + ‖b-d‖² + ‖d-a‖² = 3(‖a‖² + ‖b‖² + ‖d‖²) - ‖a+b+d‖²

The left side is at least `3 · 4 = 12`, because each of the three distances is at least 2. The
right side is at most `3 · 3 (R-1)²`, because each centre is within `R-1` of the origin and the
subtracted term is not negative. So

    12 ≤ 9 (R-1)²,   hence   (R-1)² ≥ 4/3,   hence   R ≥ 1 + 2/√3.

It is tight: three circles whose centres are the vertices of an equilateral triangle of side 2 fit
exactly, each touching the other two and the container.

## Why this identity and not another

The identity is the case `k = 3` of

    Σ_{i<j} ‖cᵢ - cⱼ‖² = k Σᵢ ‖cᵢ‖² - ‖Σᵢ cᵢ‖²

Reading it as a bound on the largest angular gap gives `ρ√(2 - 2cos(2π/k))`: for three points
`ρ√3`, which is tight, and for four points `ρ√2`, which is also tight — but the *squared* form
above loses too much for `k = 4` (it gives only `ρ ≥ √1.5` where `√2` is the truth). So a fourth
circle needs the angle argument, while three are settled by algebra alone.

## In Lean

`Proof.lean` proves `SquarePacking.cirincir_3_lower_bound`. The identity is one `ring` after
rewriting both sides in coordinates; the rest is `nlinarith` against `‖cᵢ‖ + 1 ≤ R`.
