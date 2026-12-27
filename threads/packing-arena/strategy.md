# Packing Arena: where the value is

Numbers from live arena data (`/workspace/arena_live`, 2026-12-27):

* 36,574 cases in 144 families; **670 proved**, 5,338 flagged `trivial`, 31,146 with a deposited
  arrangement, **30,566 unproved and non-trivial**.
* 78 families carry an Erich Friedman page plus a minmaxarena link, i.e. the value is literature.
  **66 families have no Friedman page at all** — crosses, dominoes, L-trominoes, T-tetrominoes and
  "tans" in every container, plus the synthetic container/ piece pairs (crossinhex, taninpen, …).
  Those are novel by construction: nobody has proved, and mostly nobody has asked, what 4 crosses in
  a heptagon cost. Every first proof there is a new theorem.
* The `trivial` flag is not the same as proof: of the trivial-but-unproved cases, about **500 are
  area-tight exact fillings** (e.g. L-trominoes filling a cross, where `n * 3 = 5 * s^2` exactly) and
  the rest are single-piece or grid cases whose value comes from an easy diameter or side count.

## Ranked programmes

### 1. The two-piece sweep (do this next)

For **any** container `C`, convex or not, two unit circles fit iff two points of the rounded erosion
`C ⊖ B(1)` are at distance at least two. So the optimum is the smallest `s` for which the erosion has
diameter two. One theorem, then a diameter computation per shape. The arena's `cirin*/2` row:

| container | value | state |
|---|---|---|
| circle | 2 | proved |
| domino | 2 | proved |
| square | 2 + sqrt 2 | proved |
| tan | 2 + 2 sqrt 2 | proved |
| triangle | 2 + 2 sqrt 3 | proved |
| hexagon | 1 + 2/sqrt 3 | ours, submitted 17594 |
| pentagon | sqrt5 + 2 sqrt(5 - 2 sqrt5) - 1 | argument done, not in Lean |
| octagon | 2 tan(pi/8) (1 + cos(pi/8)) = 1.593793989477 | same even-gon formula as the hexagon |
| heptagon | -2 - 4 cos(pi/7) + 8 cos^2(pi/7) + … | needs cos(pi/7) identities only |
| cross | 2 | **novel**; erosion of a plus shape, diameter corner to corner |
| L-tromino | 2 | **novel** |
| T-tetromino | 2 | **novel** |

Seven cases, one theorem, and three of them are first-of-their-kind. The pentagon taught the trap:
for a pentagon the half-plane relaxation is strictly weaker than the diameter, so use the support
function; for non-convex containers the general theorem is what carries you, not convex duality.
Each case starts with an independent numeric check of the value, since the synthetic families' values
come from the arena's own search, not from a paper.

### 2. The area-tight programme (the volume win)

One measure-theoretic lemma — disjoint measurable pieces inside the container, so `sum of areas <=
area of container` — plus one parametric tiling construction per tiling family. That closes the ~500
exact-filling cases, and each case statement becomes a five-line instantiation which can be generated
by a script. This is score, not novelty: the tilings are known, the formal artefact is not.

### 3. The novel frontier

Non-convex pieces at `n >= 3` (crosses in hexagons, L-trominoes in pentagons, …). No literature
exists, so any optimality proof is new mathematics — and there is no off-the-shelf machinery, because
a cross can rotate and its configuration space is not a disk. The two-piece sweep is the foothold and
the sanity check on the arena's own values.

### 4. The literature-level target

`triinsqu` (squares in a triangle): Friedman records no optimality proof for 5 to 15 squares, and the
arena's values there are decimals, i.e. numerical conjectures (`1.803169100047`, `2.287509484142`, …).
Nailing any one of those is a real-world result, not an arena point. It needs the exact algebraic form
found first, then a computer-assisted bound, and it is the one programme here that can fail honestly.
