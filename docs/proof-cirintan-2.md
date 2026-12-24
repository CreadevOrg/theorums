# Two unit circles need a tan of leg 2 + 2√2

The record is `2+2*sqrt(2)` and Yinfeng Xu proved it; the site has **no Lean proof of it**, so this
is a first-Lean-proof target rather than new mathematics. The argument below is short enough to be
worth writing down before any Lean.

## Statement

`cirintan/2`: two unit circles in `Tan s`, the open right isosceles triangle of leg `s`. The least
such `s` is `2 + 2√2`.

## The proof

Write `c₁`, `c₂` for the two centres. An isometry carries `Circle 1` to the open disk of radius 1
about its image of the origin, so each circle has radius 1 and the two disks are disjoint.

**Containment.** A disk of radius 1 about `c` lies in `Tan s` exactly when its centre is at distance
at least 1 from each of the three boundary lines:

    c 0 ≥ 1,   c 1 ≥ 1,   c 0 + c 1 ≤ s - √2.

**Disjointness.** Two disjoint open disks of radius 1 have centres at distance at least 2:

    2 ≤ |c₁ - c₂|.

**The bound.** Both centres lie in `T = {p | p 0 ≥ 1, p 1 ≥ 1, p 0 + p 1 ≤ s - √2}`, a right
isosceles triangle with legs `L = s - √2 - 2`. For `p, q ∈ T` write `p = (1+a, 1+b)` and
`q = (1+a', 1+b')` with `a, b, a', b' ≥ 0` and `a+b, a'+b' ≤ L`. Then `|a - a'| ≤ L` and
`|b - b'| ≤ L`, so

    |p - q|² = (a-a')² + (b-b')² ≤ 2L².

Hence `4 ≤ |c₁ - c₂|² ≤ 2(s - √2 - 2)²`, so `2 ≤ √2 (s - √2 - 2)`, that is

    s ≥ 2 + √2 + √2 = 2 + 2√2.

**Attainment.** At `s = 2 + 2√2` the centres `(1, 1+√2)` and `(1+√2, 1)` satisfy all three
containment inequalities with equality on the hypotenuse, and their distance is exactly 2. The two
disks are therefore inside and touching, and the packing exists.

## Why this is a good first formalisation

* The geometry is three half-planes, one distance inequality and one diameter estimate — no case
  analysis, no trigonometry, no search.
* The same shape of argument gives every `n = 2` case where the container is a triangle and the
  piece is a disk, so the Lean lemmas carry over: `cirintan/2` is infrastructure as much as a
  deposit.
* It is not `trivial` and not `fills`, so unlike `squintri/1` and `taninsqu/8` there is something
  to prove.
