# The next needle: ranking the open cases by how far the area bound is

2026-12-27. `labs/needles.py` computes the tables below from the arena records; it takes four
seconds and needs nothing but the data directory.

    curl -sSL -o arena.tgz https://codeload.github.com/Darkstorme697/PackingArena-Verify/tar.gz/refs/heads/main
    tar xzf arena.tgz && python3 labs/needles.py --data ./PackingArena-Verify-main

The snapshot used here is that tarball, fetched 2026-12-27: **36574 records with a packing, 31108
open** (no `proved`, no `trivial`), 534 area-tight fills. The records of the cases this note turns
on (`hepincir/2`, `hepinoct/2`, `hepinhep/2`, `octintri/2`) were re-read from the live site
(`https://packingarena.pages.dev/data/records/...`, which redirects to the repository) and are
identical to the tarball. *Open* here means `best.proved` is absent — the arena carries a few
proofs elsewhere, and the lower bound that matters is `credits.lower_bound`.

## What is being measured

A **needle** is a case that is not area-tight: the value is not the area bound, so a proof has to
produce the difference. For every case we compute, with `n` pieces of unit size in the container of
size 1,

    area bound  s_area = sqrt(n * area(piece) / area(container))
    ratio       value / s_area                (1 exactly when the pieces fill it)
    factor      ratio of the n = 1 case of the same family
    excess      ratio - factor

Two lessons from the tables:

* the **raw** ratio puts cases whose container is not a convex body on top, and those gaps are not
  needles — every one of the top fourteen raw cases carries a flag;
* the ratio alone cannot tell a packing gap from a **shape** gap. `triincir/3` has 1.4828, but its
  `n = 1` case has 1.5551: three triangles in a circle are *more* efficient than one, so the whole
  gap is the triangle's circumradius, not the packing. The `excess` column removes this class, and
  it is why the ranking below is worth more than the raw one.

The flags, as implemented in the script:

| flag | meaning | why it is not a needle |
| --- | --- | --- |
| `S` | the container is a `cross`, `l-tromino`, `t-tetromino` or a `domino` | it is not a convex body, or is 2:1; the arms / the notch / the short dimension cannot hold a piece, which needs no packing argument |
| `P` | the piece is a `cross`, `l-tromino` or `t-tetromino` | the gap is at least partly the piece's own concavity; the values come out rational (`tint/4 = 5/2`, `tint/6 = 3`, `crossinsqu/6 = 7`), i.e. staircases read off a row count |
| `F` | `excess <= 0` | the case is no less efficient than one piece in the same container, so all the slack is the piece/container pair |
| `W` | `value(2) - value(1)` is one full piece width | the second piece is a translate of the first: the container grew by one width and nothing interlocked — a strip in disguise |

Among the 31108 open cases: 6251 have none of `S`, `P`, `F`; 13148 are `F` only, 6440 `SF`, 3235
`PF`, 880 `SPF`, 650 `S`, 484 `SP`, 20 `P`.

## The raw ranking, largest ratio first

| family | n | value | value | area bound | ratio | flags |
| --- | --- | --- | --- | --- | --- | --- |
| crossincross | 2 | `2.662259223583` | 2.66226 | 1.41421 | 1.8825 | SP |
| penincross | 2 | `sqrt(10-2√5)/4+sqrt(10+2√5)/4` | 1.53884 | 0.82957 | 1.8550 | S |
| hepincross | 2 | `-1/2+4cos²(π/7)+2sin(π/7)…` | 2.12000 | 1.20564 | 1.7584 | SF |
| crossint | 2 | `sqrt(10-2√5)/5+3sqrt(10+2√5)/5` | 2.75276 | 1.58114 | 1.7410 | SPF |
| triincross | 3 | `sqrt(3)/2` | 0.86603 | 0.50971 | 1.6990 | S |
| triint | 2 | `12/11-2sqrt(3)/11` | 0.77599 | 0.46530 | 1.6677 | S |
| penint | 2 | `sqrt(10-2√5)/4+sqrt(10+2√5)/4` | 1.53884 | 0.92749 | 1.6591 | SF |
| crossincross | 3 | `2sqrt(2)` | 2.82843 | 1.73205 | 1.6330 | SP |
| hepint | 2 | `2sin(π/7)cos(π/7)+4sin(π/7)cos²(π/7)` | 2.19064 | 1.34795 | 1.6252 | SF |
| triincross | 1 | `-3+2sqrt(3)` | 0.46410 | 0.29428 | 1.5771 | SF |
| octint | 2 | `1+sqrt(2)` | 2.41421 | 1.55377 | 1.5538 | SF |
| lint | 2 | `sqrt(10+2√5)/2` | 1.90211 | 1.22474 | 1.5531 | SP |

`crossincross/2` is the biggest gap in the arena and it is not a needle: a plus cannot use the
corners of the plus that holds it, and the piece has the same problem inside itself. The same
reading applies to every `*int` (T-tetromino container) row. Note also that `hepint/2`, at 1.6252,
is `F`: the `n = 1` case of the same pair is at least as far from its area bound, so two heptagons
in a T-tetromino are cheaper than one.

## After the flags: 6251 cases carry none, 5780 of them with `n >= 2` to rank

| family | n | value | value | area bound | ratio | factor | excess | recorded lower bound |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **hepincir** | 2 | `2sin(π/7)cos(π/7)+4sin(π/7)cos²(π/7)` | 2.190643 | 1.520993 | **1.4403** | 1.0715 | 0.3688 | 2.076521396572 |
| octintri | 2 | `2+2√2+2√3/3+√6/3` | 6.799624 | 4.722452 | 1.4399 | 1.3133 | 0.1266 | 6.595754112725 |
| hepintri | 2 | `2-4cos(π/7)+4cos²(π/7)+…` | 5.843558 | 4.096867 | 1.4263 | 1.3223 | 0.1041 | 5.673161958439 |
| squinpen | 2 | `4sqrt(1-2/√5)+√5-2` | 1.535747 | 1.078178 | 1.4244 | 1.2289 | 0.1955 | 1.251475720321 |
| hexinpen | 2 | `3√(10-2√5)/10-√(10+2√5)/10-√3+√15` | 2.465852 | 1.737867 | 1.4189 | 1.1355 | 0.2834 | 2.152725393587 |
| peninhep | 2 | `1.380198731231` | 1.380199 | 0.973088 | 1.4184 | 1.1759 | 0.2425 | 1.209955771604 |
| octinpen | 2 | `5/2+3√5/2-7√(10-2√5)/5-…` | 3.356053 | 2.369150 | 1.4166 | 1.1221 | 0.2944 | 2.867534827041 |
| hepinhep | 2 | `2` | 2.000000 | 1.414214 | 1.4142 | 1.0000 | 0.4142 | 1.801937735804 |
| hepinpen | 2 | `2.898100301891` | 2.898100 | 2.055310 | 1.4101 | 1.1374 | 0.2727 | 2.471860784837 |
| squinhep | 2 | `3+4cos(π/7)-8cos²(π/7)-…` | 1.022890 | 0.741870 | 1.3788 | 1.2637 | 0.1151 | 0.895715808800 |
| hepinsqu | 2 | `-2cos(π/7)-2cos²(π/7)-…` | 3.687546 | 2.695890 | 1.3678 | 1.1713 | 0.1965 | 3.544843757300 |
| hepinoct | 2 | `1.676645667035` | 1.676646 | 1.226872 | 1.3666 | 1.0712 | 0.2954 | 1.589300670839 |

Every one of the top twelve has `n = 2`, and that is not an accident: two pieces is the first
number at which the *container* has to be big enough for a union that is not a translate of one
piece, and a polygon's circumradius is what makes that union expensive.

## How much the second piece costs

`value(2) - value(1)`, in units of the piece's smallest width:

| family | value(2) | value(1) | difference | smallest width | share | reading |
| --- | --- | --- | --- | --- | --- | --- |
| hepincir | 2.190643 | 1.152382 | 1.038261 | 2.190643 | 0.4740 | interlocks |
| octintri | 6.799624 | 4.385411 | **2.414214** | 2.414214 | **1.0000** | `W`: exactly one octagon width, `1+√2` |
| hepintri | 5.843558 | 3.830469 | 2.013089 | 2.190643 | 0.9189 | nearly a full width |
| squinpen | 1.535747 | 0.936860 | 0.598887 | 1.000000 | 0.5989 | interlocks |
| hexinpen | 2.465852 | 1.395386 | 1.070466 | 1.732051 | 0.6180 | interlocks |
| peninhep | 1.380199 | 0.809107 | 0.571092 | 1.538842 | 0.3711 | interlocks |
| octinpen | 3.356053 | 1.879813 | 1.476240 | 2.414214 | 0.6115 | interlocks |
| hepinhep | 2.000000 | 1.000000 | 1.000000 | 2.190643 | 0.4565 | interlocks |
| hepinpen | 2.898100 | 1.652953 | 1.245147 | 2.190643 | 0.5684 | interlocks |
| hepinoct | 1.676646 | 0.929265 | 0.747380 | 2.190643 | 0.3412 | interlocks |

The octagon-in-a-triangle case is the one this probe removes: its record value is exactly
`octintri/1 + (1+√2)`, one octagon's width across flats, so the second octagon is a translate and
the triangle merely grew by a width in both legs. That is a strip argument in the only sense that
matters here — the area bound is far off because a triangle's area grows quadratically in a linear
growth of the legs — so it is not a needle. `hepintri/2` at 0.9189 is borderline and is kept in the
list with that caveat.

## The separating-line width bound

Two disjoint convex pieces in a convex container are cut apart by a line. Along its normal `u` the
widths add, so for every `u`

    s * w_container(u) >= w_piece1(u) + w_piece2(u) >= wmin(piece1) + wmin(piece2)

    hence   s >= (wmin(piece1) + wmin(piece2)) / wmax(container).

| family | value | width bound | recorded lower bound | bound is short by |
| --- | --- | --- | --- | --- |
| **hepincir** | 2.190643 | **2.190643** | 2.076521 | **0.00 % — sharp** |
| **hepinoct** | 1.676646 | **1.676646** | 1.589301 | **0.00 % — sharp** |
| octintri | 6.799624 | 4.828427 | 6.595754 | 28.99 % |
| hepintri | 5.843558 | 4.381286 | 5.673162 | 25.02 % |
| squinpen | 1.535747 | 1.236068 | 1.251476 | 19.51 % |
| hepinsqu | 3.687546 | 3.098037 | 3.544844 | 15.99 % |
| hexinpen | 2.465852 | 2.140933 | 2.152725 | 13.18 % |
| squinhep | 1.022890 | 0.890084 | 0.895716 | 12.98 % |
| squinoct | 0.876699 | 0.765367 | 0.828427 | 12.70 % |
| octinpen | 3.356053 | 2.984132 | 2.867535 | 11.08 % |
| hepinpen | 2.898100 | 2.707784 | 2.471861 | 6.57 % |
| hepinhex | 2.271666 | 2.190643 | 2.076521 | 3.57 % |
| hepinhep | 2.000000 | 1.949856 | 1.801938 | 2.51 % |
| peninhep | 1.380199 | 1.369698 | 1.209956 | 0.76 % |

The widths of the unit shapes, which the bound needs (`labs/needles.py` samples them; the odd
polygons are **not** of constant width, which is the trap this table exists to avoid):

    circle 2 constant · triangle 0.866–1 · square 1–1.414 · pentagon 1.5388–1.6180
    hexagon 1.7321–2 · heptagon 2.1906–2.2470 · octagon 2.4142–2.6131

A regular heptagon is 2.1906 wide across a side and 2.2469 across a vertex, so it is not of
constant width, and the first version of this analysis was wrong because it assumed that it was.
`hepincir/2` survives: a *disk* container has constant width `2s`, so only the piece's **minimum**
width is needed, and that minimum is `r + R` for the heptagon.

## The five candidates, ranked

Order is the ratio column of the survivors' table; each entry gives the numbers a proof would have
to produce, whether the second piece interlocked, and whether the separating line already reaches
the value.

1. **`hepincir/2` — two unit heptagons in a circle, radius `r + R`.**
   value 2.1906431, area bound 1.5209930, ratio **1.4403**, factor 1.0715, excess 0.3688,
   `value(2) - value(1)` = 0.474 widths; recorded lower bound 2.0765214 (Graham, carried from
   `cirincir/2`), so a credited lower bound gains **5.2 %**. Width bound **2.1906431 = the value,
   exactly**: no arrangement search. Details below.
2. **`hepintri/2` — two unit heptagons in a triangle.** value 5.8435581, area bound 4.0968671,
   ratio 1.4263, factor 1.3223, excess 0.1041; lower bound 5.6731620. The second heptagon costs
   0.919 widths, so the pair is close to a translate and the gap is mostly the triangle's corners;
   the width bound (4.381) is 25 % short, so a corner lemma is everything.
3. **`squinpen/2` — two unit squares in a pentagon.** value 1.5357473, area bound 1.0781780,
   ratio 1.4244, factor 1.2289, excess 0.1955, second piece 0.599 widths; lower bound 1.2514757.
   The piece is the cheapest convex shape in the arena and the pentagon's 108° corners force the
   pair apart; the width bound is 19.5 % short.
4. **`hexinpen/2` — two unit hexagons in a pentagon.** value 2.4658522, area bound 1.7378672,
   ratio 1.4189, factor 1.1355, excess 0.2834, second piece 0.618 widths; lower bound 2.1527254.
   Same shape of problem as (3) with exact `√3` and `√5`; width bound 13.2 % short.
5. **`peninhep/2` — two unit pentagons in a heptagon.** value 1.3801987, area bound 0.9730880,
   ratio 1.4184, excess 0.2425, second piece 0.371 widths; lower bound 1.2099558. The width bound
   `2 (r₅+R₅)/(r₇+R₇) = 1.3697` is only **0.76 % short** of the value: this is the cheapest full
   optimality in the table, one sharpening of the separating argument away.

Outside the five: **`octinpen/2`** (1.4166) and **`hepinhep/2`** (1.4142, the largest excess of
all, 0.4142, and the cleanest value in the arena, exactly `2`) are the next two. The heptagon
container is where the width bound fails by 2.51 % — the heptagon's own width variation
(2.1906 → 2.2470) is exactly what has to be paid — so `hepinhep/2` is the case that needs a real
arrangement and a sharper idea. **`hepinoct/2`** (1.3666) is the second free win, see below.

## The top candidate: `hepincir/2`

### The statement

From `python3 -m packing_verify.lean hepincir 2 lower_bound --value "2*sin(pi/7)*cos(pi/7)+4*sin(pi/7)*cos(pi/7)*cos(pi/7)"`,
verbatim; the file is `threads/packing-arena/hepincir-2-lower-bound/statement.lean`:

```lean
theorem hepincir_2_lower_bound :
    (2 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) + 4 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 2 (RegularPolygon 7 1) (Circle (Real.toNNReal s)))} := by
  sorry
```

and the optimal form, which additionally needs the arrangement:

```lean
theorem hepincir_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (RegularPolygon 7 1) (Circle (Real.toNNReal s)))} (2 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) + 4 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) := by
  sorry
```

That value is `r + R` in disguise: `compare_values` of it against `(1+cos(pi/7))/(2*sin(pi/7))`
returns `0`, exactly. The record already carries the width bound as its value, which is the first
piece of evidence that the case is a width case.

### The proof, in three steps

1. **Separate.** The two images are disjoint convex sets, so a line separates them: `∃ u, ‖u‖ = 1`
   with the projections of the two pieces on `u` disjoint.
2. **Add the widths.** Both projections sit inside the projection of the disk, which is `[-s, s]`:
   `2s >= w(K1,u) + w(K2,u)`. Every isometric image of the unit heptagon has width at least
   `r + R` in every direction (next subsection), so `s >= r + R`.
3. **Attain it** (only for the `optimal` form). The record's certificate passes the arena's exact
   check and is clean: one heptagon with its own side on the `y` axis from `(0,-1/2)` to `(0,1/2)`
   and its opposite vertex at `(r+R, 0)`, the other its point reflection through the origin. They
   share that side, both far vertices are at distance `r + R` from the origin and every other
   vertex is nearer (`(0, ±1/2)` is at `1/2`, the next two at `1.369`), so the union is inside the
   closed disk of radius `r + R` and the pieces are disjoint as open sets.

In coordinates: `RegularPolygon 7 1` has a side on the line `x = r` (the normal `(1,0)` is one of
the seven), meeting the circle `x² + y² = R²` at `(r, ±1/2)`; translating by `(-r, 0)` puts that
side on the `y` axis, and its opposite vertex at `(-(r+R), 0)`. In Lean, step 3 is those two
translates plus convexity of the disk and strict convexity of `‖·‖`.

### The lemma that will be hard

```lean
/-- The width of the unit regular heptagon is at least `r + R` in every direction:
`r + R` is the width across a side (inradius plus circumradius), and no direction does better. -/
lemma heptagon_width (u : ℝ²) (hu : ‖u‖ = 1) :
    1 / (2 * Real.tan (Real.pi / 7)) + 1 / (2 * Real.sin (Real.pi / 7))
      ≤ (⨆ p ∈ RegularPolygon 7 1, ⟪u, p⟫) - (⨅ p ∈ RegularPolygon 7 1, ⟪u, p⟫)
```

* **The identity.** `RegularPolygon 7 1` has normals at the angles `2πi/7` and inradius `r`, and
  vertices at `R (cos (π/7 + 2πi/7), sin (π/7 + 2πi/7))` with `R = 1/(2 sin (π/7))`. Sevenfold
  rotation and the reflection in the `x` axis put `u` at an angle `θ ∈ [0, π/7]` from the normal
  `(1,0)`. On that sector the largest projection is the vertex at angle `π/7` and the smallest is
  the vertex at angle `π`, so the width is `R (cos (π/7 − θ) + cos θ)`, and

      R (cos (π/7 − θ) + cos θ) = 2 R cos (π/14) cos (π/14 − θ)
        ≥ 2 R cos² (π/14) = R (1 + cos (π/7)) = r + R,

  with equality at `θ = 0` and `θ = π/7`; the maximum, `2 R cos (π/14) = 2.24698`, is at
  `θ = π/14`.
* **What is actually hard.** Not the identity but the reduction behind it: an extreme point of
  `⟪u, ·⟫` over the polygon is one of the seven vertices, because `RegularPolygon` is the
  intersection of seven half-planes. That is a `sorry` **already shaped in this tree**: `hep_width`
  in `threads/packing-arena/cirinhep-2-optimal/Proof.lean` states, for the eroded heptagon of
  inradius `rho` and unit `u`, `∃ j, (∀ i, u·V i ≤ u·V j) ∧ cos(π/7) u·x ≤ rho (u·V j)`, with
  `Nvec`, `Vvec`, `cos(π/7)` pinned twice (a decimal box and the cubic `8c³-4c²-4c+1`) and the
  seven-index recursion `Nvec (j+2) = 2c • Nvec (j+1) - Nvec j` in place of the pentagon's
  five-term one. `pent_width` in `../cirinpen-2-optimal/Proof.lean` is the same step for the
  pentagon. So the case is one `sorry` away from a proof of the lower bound, and the only part that
  is new is the two-sided combination `width u = h(u) + h(-u)` (apply `hep_width` at `u` and at
  `-u`), which is why this is the case to do before the corner ones. Note the contrast: the other
  lane's `cirinhep/2` is `trivial: true` and earns nothing, while `hepincir/2` is not.

### What the deposit would be

`credits.lower_bound` for `hepincir/2` is `2.076521396572` (Graham's, carried from `cirincir/2`).
A lower bound at `r + R = 2.1906431` beats it by 5.2 % and beats the area bound by 44 %, so it is
credited under the rule in `records.py` (`beats_area`, and more than `1e-6` over the recorded
bound). The case has `trivial` absent, `proved` absent, `fills` absent, and
`credits.first_lean_proof` is null everywhere in the arena, so a Lean proof of the bound is a
first for the case.

Risks, in order: (i) the support-function step above, which is `pent_width`-shaped; (ii) the
statement's shapes — `Circle (Real.toNNReal s)` and `RegularPolygon 7 1` are the shapes the
`cirincir` and `cirinpen` proofs already use, so no definition is new; (iii) the judge's pin is
older than some `cirin*/1` records, but `hepincir/2` is not one of them (its record carries a
2026-12-26 access date); (iv) the value text has no `tan`, so it survives the statement writer
unchanged.

### The second free win in the same breath

**`hepinoct/2`** — two unit heptagons in an octagon — has width bound
`2 (r + R) sin(π/8) = (1 + cos(π/7)) sin(π/8) / sin(π/7) = 1.6766456670342`, and the record's value
is `1.676645667035`, so the same argument reaches it. One caveat: that value is a **twelve digit
decimal**, not an exact expression, so an `optimal` statement has to name the exact value
`(1+cos(π/7)) sin(π/8) / sin(π/7)`, which lies about `7e-13` below the record's decimal. That is
consistent — the record's packing is at the slightly larger decimal — but any comparison against
the record has to be read with it in mind. `hepincir/2` has no such wrinkle, which is why it is
first.

## What is not a needle, with the numbers

* `crossincross/2` — 1.8825, the largest raw gap in the arena, `SP`. The container's arms and the
  piece's own notch are the gap; a plus in a plus at any `n` is a staircase count.
* `hepincross/2` — 1.7584, `SF`: even in a T-tetromino-like container a *single* heptagon is as
  inefficient as two.
* `crossint/2` — 1.7410, `SPF`: both effects at once.
* `triincir/3` — 1.4828, but the `n = 1` case is 1.5551: the triangle's circumradius is the whole
  story, and the three-piece packing is *more* efficient than one piece.
* `octintri/2` — 1.4399, `W`: `6.799624 = 4.385411 + (1 + √2)`, one octagon's width across flats,
  so the second octagon is a translate and the triangle grew by a width in both legs.
* `tint/4 = 5/2`, `tint/6 = 3`, `crossinsqu/6 = 7` — rational values with a polyomino piece: rows
  and parity, not geometry.
* any `fills` case (534 of them) — area-tight by definition, and `trivial` on top.

## Next actions

1. `hepincir/2`: write `Proof.lean` from the challenge file (keep its module header and
   definitions, add `public import Mathlib.Tactic`), take `Nvec`/`Vvec`/`hep_width` from
   `../cirinhep-2-optimal/Proof.lean`, close that `sorry`, combine it with its `-u` twin into
   `heptagon_width`, then the separating-line step and the `lowerBounds` statement. Judge it, then
   deposit as `lower_bound`.
2. `hepinoct/2`: the same lower bound at `(1+cos(π/7)) sin(π/8) / sin(π/7)`, after (1) compiles.
3. `peninhep/2`: sharpen the separating argument by 0.76 %; the sharpening is the width variation
   that `hepinhep/2` needs by 2.51 %, so the two come together.
4. `hepintri/2`, `squinpen/2`, `hexinpen/2`, `octintri/2`: these need a *corner* lemma — how deep a
   `k`-gon corner can enter an `m`-gon corner — which the arena has no proof of anywhere. Worth one
   session of geometry before any Lean.
