# A unit square needs a triangle of side 1 + 2/√3

Not a deposit: `squintri/1` is `trivial: true` on the site, so no proof of it is credited. This
note is here because the lemma is clean, it is the one case in the family where the
rotation-allowed optimum can be proved by hand, and it may be useful for corner arguments.

## Statement

If an equilateral triangle of side `s` contains a unit square, then `s ≥ 1 + 2/√3`.

## Proof

Let `ρ = s√3/6` be the inradius and `u₁, u₂, u₃` the outward unit normals of the sides, so that
`u₁ + u₂ + u₃ = 0` and, with the incentre at the origin, `T = {x | uⱼ·x ≤ ρ}`.

Let the square have centre `c` and unit side directions `e₁ ⊥ e₂`. Its width in a unit direction
`u` is `w(u) = |u·e₁| + |u·e₂|` and its support function is `h(u) = u·c + w(u)/2`.

Containment gives `h(uⱼ) ≤ ρ` for each `j`. Summing over the three sides,

    3ρ ≥ Σⱼ (uⱼ·c + w(uⱼ)/2) = (Σⱼ uⱼ)·c + ½ Σⱼ w(uⱼ) = ½ Σⱼ w(uⱼ),

because the three normals sum to zero. So it is enough to know `Σⱼ w(uⱼ) ≥ 2 + √3` for every
orientation of the square.

**The trig lemma.** Rotate so that `e₁ = (1,0)`, `e₂ = (0,1)`, and write the normals as
`(cos θⱼ, sin θⱼ)` with `θ₁ = θ`, `θ₂ = θ + 2π/3`, `θ₃ = θ + 4π/3`. The sum

    f(θ) = Σⱼ (|cos θⱼ| + |sin θⱼ|)

has period `π/6`, so it suffices to treat `θ ∈ [0, π/6]`. There the signs are fixed —
`cos θ, sin θ, sin(θ+2π/3) > 0` and `cos(θ+2π/3), cos(θ+4π/3), sin(θ+4π/3) < 0` — so

    f(θ) = cos θ + sin θ − cos(θ+2π/3) + sin(θ+2π/3) − cos(θ+4π/3) − sin(θ+4π/3)
         = (2 + √3) cos θ + sin θ,

using `cos(θ±2π/3) = −½cos θ ∓ (√3/2) sin θ` and `sin(θ±2π/3) = −½sin θ ± (√3/2) cos θ`. On
`[0, π/6]` this rises to `θ = π/12` and falls after, so its minimum is at an endpoint, where
`f(0) = f(π/6) = 2 + √3`.

Hence `3ρ ≥ (2 + √3)/2`, that is `ρ ≥ (2+√3)/6`, and `s = 2√3 ρ ≥ 1 + 2/√3`.

Equality holds for the axis-parallel square with a side on the base, which is the record packing.

## Checked numerically

`labs/n1-orientations.py` computes the minimal enclosing triangle at each turn angle. The minimum
over all orientations is `2.154701 = 1 + 2/√3`, at 0° and 30°, rising to `2.230710` at 15°. The
record value is attained and nothing beats it.
