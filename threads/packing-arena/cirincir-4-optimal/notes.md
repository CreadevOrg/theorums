# Four unit circles need a circle of radius 1 + sqrt(2)

The value on the record is `1+sqrt(2)`, with no proof attributed, and the lower bound on file was
2.309307341415, from Kunda Shi. So the recorded value had never been proved, and this proof also
settles it: the arrangement is on file, and the lower bound meets it.

## The lower bound, without angles

The angles of four centres about the origin are what the classical argument sorts; this proof does
without them. In the plane, four vectors cannot be pairwise at an obtuse angle. Suppose they are.
Read all the dot products through the first vector `w = v₀`, which is nonzero:

    ⟪u, v⟫ · ‖w‖² = ⟪w, u⟫ · ⟪w, v⟫ + [w, u] · [w, v]

with `[·,·]` the determinant. For `u, v ∈ {v₁, v₂, v₃}` both terms on the left of the product are
negative, so `[w, u] · [w, v] < 0`. Three numbers cannot have all three pairwise products negative,
since the product of the three is a square. So some pair has `⟪vᵢ, vⱼ⟫ ≥ 0`, and then

    ‖vᵢ - vⱼ‖² = ‖vᵢ‖² + ‖vⱼ‖² - 2⟪vᵢ, vⱼ⟫ ≤ 2(R-1)²,

while the centres are two apart, so `(R-1)² ≥ 2` and `R ≥ 1 + √2`.

The arrangement: four circles at `(±1, ±1)`, each centre `√2` from the origin, in the circle of
radius `1 + √2`.

## Why the angle argument is still wanted

The same argument gives `√2` for every `n ≥ 4`, which is sharp only at `n = 4`. For five and six
circles the values `1 + 1/sin(π/5)` and `3` need the smallest gap between consecutive centres,
which is at most `2π/n`; that is the next proof, and it needs the points sorted by angle.

## Deposited

Submission 4721, `verified` on 25 December 2026. The value was on the record with no proof at all,
so this is the first proof of it, and the first Lean proof too.
