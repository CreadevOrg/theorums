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

## Field notes, 2026-12-27 (later)

**The two-piece machine is proved** (`library/sweep.lean`): two unit disks fit in any `S` iff two
points of the rounded erosion are two apart. Everything below is a diameter, not a packing.

**The `cirin*/1` row is the cheap tier — five unproved cases, all inradius computations:**
`cirincir/1 = 1`, `cirincross/1 = sqrt 2`, `cirinl/1 = (2 + sqrt 2)/2`, `cirint/1 = 8/5`,
`cirinhep/1` (the inradius of the heptagon in sin(pi/7) form). Each is "the disk at the centre fits
iff `r >= 1`" plus one inward-containment estimate, and `polygon_erode` already does the second half
for polygons. Cheapest real deposits on the board.

**The cross, L-tromino and T-tetromino at `n = 2` (value 2) are not trivial after all.** I expected a
width argument; the width is not what binds:

* a *single* unit disk already fits in a cross of side `sqrt 2`, not 2, because the disk centred at
  the origin only needs `|x| < s/2 or |y| < s/2` pointwise, and its diagonal reaches `1/sqrt 2`;
* for `s >= 2` the erosion is easy: every point of a disk centred on the axis with `|y| <= ...`
  stays inside the horizontal strip `|y| < s/2`, so the erosion contains the segment
  `|x| < 3s/2 - 1, y = 0` and its mirror, giving diameter `3s - 2 >= 4` at `s = 2`. So the upper
  bound (two disks do fit at 2) is cheap;
* the *lower* bound (`s < 2` admits no two disks) is the work: for `s < 2` no disk lies in either
  strip, so the erosion is a small rounded body, and the proof needs the four diagonal clauses
  "`c_x +- 1/sqrt 2 < s/2 or c_y +- 1/sqrt 2 < s/2`" to bound the erosion's diameter below two.

So the cross/L/T cases need one lemma each — call it the diagonal-clause lemma — and it is the honest
novel content there, not bookkeeping.

**`triinsqu` check:** the arena's `5..15` values are decimals, `trivial: none`. Friedman's page says
no optimality proof is known in that range, so the arena is quoting a conjectured optimum; a proof of
any one of them has to first identify the exact algebraic value, which suggests `4..15` are not
algebraic in a small field and the honest route is a certified numerical bound rather than `IsLeast`.
