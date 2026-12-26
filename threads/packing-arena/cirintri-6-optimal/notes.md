# Six unit circles in an equilateral triangle need side 4 + 2√3

`cirintri/6` carries the same value `4 + 2√3` = 7.46410 as `cirintri/5`, again *proved on paper*
without a Lean proof. The lower bound `s ≥ 4 + 2√3` already follows from `cirintri/5`, since five
circles are six circles with one missing; what remains is showing that the value is attained, and
that is where six is different from five.

## The arrangement

The five centre arrangement of `cirintri/5` sits in the inner triangle of side `4` and inradius
`2/√3`, whose *vertices* are the points `−4/√3` (left), `2/√3 ± 2` (right). A unit disk at the left
vertex is inside the triangle — it touches the two slanted sides and misses the base by one — and it
is exactly `2` from both circles at `(−1/√3, ±1)`, since the offset is `(√3, 1)`. Six circles are
therefore at least as easy as five, and the bound is again attained:

    (2/√3, −2), (2/√3, 0), (2/√3, 2), (−1/√3, −1), (−1/√3, 1), (−4/√3, 0).

The lower bound is the pigeonhole of `cirintri/5` unchanged (any five of the six centres already
force `s ≥ 4 + 2√3`).

The Lean file is [`threads/packing-arena/cirintri-6-optimal/Proof.lean`](https://github.com/CreadevOrg/theorums/blob/staging/threads/packing-arena/cirintri-6-optimal/Proof.lean).
