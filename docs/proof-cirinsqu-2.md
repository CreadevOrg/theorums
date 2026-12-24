# Two unit circles need a square of side 2 + √2

The record is `2+sqrt(2)`, and unlike `cirintan/2` the record carries **no optimality attribution at
all** — no proof is named for this value, so both the mathematical and the Lean credit are open.

## Statement

`cirinsqu/2`: two unit circles in `Square s`, the open square of side `s`. The least such `s` is
`2 + √2`.

## The proof

Write `c₁`, `c₂` for the two centres. An isometry carries `Circle 1` to the open disk of radius 1
about its image of the origin, so each circle has radius 1 and the two disks are disjoint.

**Containment.** A disk of radius 1 about `c` lies in `Square s` exactly when its centre is at
distance at least 1 from each of the four sides:

    c 0 ≥ 1,   c 0 ≤ s - 1,   c 1 ≥ 1,   c 1 ≤ s - 1.

The proof is the same push as in `cirintan/2`: if the centre were closer than 1 to a side, a point
of the disk a little past the centre would lie outside the square, and the disk is not inside it.

**Separation.** Two disjoint disks of radius 1 have centres at least 2 apart: the midpoint of a
closer pair would be strictly inside both.

**Together.** Both centres lie in the closed square `[1, s-1]²`, so each coordinate differs by at
most `s - 2`, and

    4 ≤ dist² ≤ 2 (s - 2)²,

so `s ≥ 2 + √2`. Conversely, centres at `(1, 1)` and `(1+√2, 1+√2)` are 2 apart and both are at
least 1 from every side when `s = 2 + √2`, so the bound is attained.

## In Lean

`Proof.lean` proves `SquarePacking.cirinsqu_2_optimal`, an `IsLeast` statement: 0 errors, 0
`sorry`s, and the six checkers that come with Lean accept it.

## What is new

The value is classic and the argument is elementary, so the mathematical novelty is small. What is
not in doubt is that no proof of it is recorded: the arena's `best.proved` is empty, and the Lean
proof did not exist. This is the first of both.
