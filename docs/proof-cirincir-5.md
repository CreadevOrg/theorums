# Five unit circles need a circle of radius at least 1 + √2

`cirincir/5` had no lower bound at all: the value `1 + √(50+10√5)/5` = 2.70130 is on the record
without a proof, and nobody had recorded a bound for it. This is the first one, at
1 + √2 = 2.41421. The areas of five unit circles only give √5 = 2.23607, so the bound is new
information about the case.

## The proof, in two lines

Among any four vectors of the plane, two have a non-negative dot product — four vectors cannot be
pairwise obtuse. The proof is in [the four-circle page](proof-cirincir-4.md); it reads the dot
products through one of the four vectors and uses that three numbers cannot have all three pairwise
products negative.

Take any four of the five centres. Two of them, `cᵢ` and `cⱼ`, have `⟪cᵢ, cⱼ⟫ ≥ 0`, so

    ‖cᵢ - cⱼ‖² = ‖cᵢ‖² + ‖cⱼ‖² - 2⟪cᵢ, cⱼ⟫ ≤ 2(R - 1)²,

while the circles are disjoint, so `‖cᵢ - cⱼ‖² ≥ 4`. Hence `(R - 1)² ≥ 2`.

## What is missing

The value is 2.70130 and this bound is 2.41421; the gap is the angular structure the four-vector
lemma cannot see. Five centres must have two whose directions differ by at most `2π/5`, and that
pair is at most `2ρ sin(π/5)` apart, which gives `ρ ≥ 1/sin(π/5)` — the value. The step needs the
centres in angular order, and one corner has to be added: a centre near the origin is about `ρ`
from every other one, which is why the honest bound is

    R ≥ 1 + min(2, 1/sin(π/n)),

recorded in `projects/packing_arena/lanes/next.md` along with the route through Lean.

The Lean file is [`threads/packing-arena/cirincir-5-lower-bound/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirincir-5-lower-bound/Proof.lean).
