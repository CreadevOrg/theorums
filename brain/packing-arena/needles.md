# needles — the decision (session task T014)

2026-12-27. The reconnaissance is on `staging` (`labs/needles.md`, `labs/needles.py`); this is the
decision it was gathered for. Method: `python3 labs/classify.py --data
/workspace/arena/PackingArena-Verify-main` — the record parser and shape tables are re-used from
`labs/needles.py`, and every unproved case is put into exactly one bucket. Data snapshot: the
`Darkstorme697/PackingArena-Verify` `main` tarball of 2026-12-27, **36 574 records with a packing,
35 904 with no proof on file**.

## The classification (all 35 904 unproved cases)

| bucket | count | rule |
| --- | --- | --- |
| **area-tight** | **4 796** | `value =` area bound: `fills`, `trivial`, or `ratio = 1` to 1e-9. Nothing to prove. |
| **strip-explained** | **24 858** | `value >` area bound, but a two-line shape/strip argument is the whole story. Not a needle. |
| **needle** | **6 250** | convex piece in a convex container, positive multi-piece excess, no strip. |

`strip-explained` breaks down into the four flags of `labs/needles.py` (overlapping; a case may carry
several): `S` container not a convex body (cross / L / T) or 2:1 (domino) — 8 454; `P` piece not a
convex body — 4 619; `F` no more efficient than one piece of the same family (`excess ≤ 0`) —
23 703; `W` the second piece is a translate, `value(2) − value(1)` equal to one full piece width —
1 only (`octintri/2`).

| flag | meaning | why it is not a needle |
| --- | --- | --- |
| `S` | non-convex or 2:1 container | the arms / the notch / the short dimension cannot hold a piece; read off the shape, no packing argument |
| `P` | non-convex piece | the gap is at least partly the piece's own concavity; values come out rational (row counts) |
| `F` | `excess ≤ 0` | one piece in the same container is already at least as far from its area bound; the slack is the shape pair, not the packing |
| `W` | `value(2) − value(1) =` one piece width | the second piece is a translate and the container merely grew by a strip |

**Of the 6 250 needles, only 15 have `n = 2`.** The other 6 235 have `n ≥ 3` and each needs a
pigeonhole / corner lemma on top of the two-piece machinery; they are not this decision. (471 of the
needles have no `n = 1` calibration, so `F` cannot fire for them; the 15-vs-6 235 split is the one
that matters here.)

## The 15 two-piece needles, by excess (ratio − the `n = 1` shape factor)

```
hepinhep/2   2.00000  1.41421  1.4142  1.0000  0.4142   lower 1.80193773580
hepincir/2   2.19064  1.52099  1.4403  1.0715  0.3688   lower 2.07652139657   <- width bound is exact
hepinoct/2   1.67665  1.22687  1.3666  1.0712  0.2954   lower 1.58930067083   <- width bound is exact
octinpen/2   3.35605  2.36915  1.4166  1.1221  0.2944   lower 2.86753482704
hexinpen/2   2.46585  1.73787  1.4189  1.1355  0.2834   lower 2.15272539358
hepinpen/2   2.89810  2.05531  1.4101  1.1374  0.2727   lower 2.47186078483
hepinhex/2   2.27167  1.67254  1.3582  1.0939  0.2644   lower 2.07652139657
peninhep/2   1.38020  0.97309  1.4184  1.1759  0.2425   lower 1.20995577160
hepinsqu/2   3.68755  2.69589  1.3678  1.1713  0.1965   lower 3.54484375736
squinpen/2   1.53575  1.07818  1.4244  1.2289  0.1955   lower 1.25147572032
squinoct/2   0.87670  0.64359  1.3622  1.1892  0.1730   lower 0.82842712474
squinhep/2   1.02289  0.74187  1.3788  1.2637  0.1151   lower 0.89571580882
hepintri/2   5.84356  4.09687  1.4263  1.3223  0.1041   lower 5.67316195843
hexinhep/2   1.69123  1.19579  1.4143   -       -        lower 1.50301736145
octinhep/2   2.30680  1.63016  1.4151   -       -        lower 2.09497601494
```

(`octintri/2` is the `W` case above and has already been removed from the needle bucket, so it is not
in this list even though its raw ratio is 1.4399.)

Only **two** needles have their value *equal* to the separating-line width bound
`(wmin(K) + wmin(K)) / wmax(C)`: `hepincir/2` and `hepinoct/2`. Those are the two whose lower bound
needs no arrangement search — a width lemma plus one separation line — which is the cheapest shape of
proof in the arena (`library/sweep.lean` made the `cirin*/2` row exactly this).

## The decision: `hepincir/2`

**The single best needle is `hepincir/2` — two unit regular heptagons in a circle, least radius
`r + R = 2.1906431337674`.**

Why it, and not the eleven above it in the raw ranking or the one with the largest excess:

* It is the **largest-excess two-piece needle whose value is exactly the width bound**. `hepinhep/2`
  has a larger excess (0.4142) but its width bound is 2.51 % short and needs a real arrangement plus a
  sharper idea (the heptagon container's own width variation, 2.1906 → 2.2470); `octinpen/2`,
  `hexinpen/2`, `hepinpen/2` … are 6–13 % short at the width bound and need a corner lemma the arena
  has no proof of anywhere.
* It is the **cleaner of the two exact width cases**: its value is an exact expression in
  `sin(π/7), cos(π/7)` (`hepinoct/2`'s is a twelve-digit decimal), and the container is a *disk*
  (constant width `2s`), so no corner or elongation term enters.
* Its one hard lemma is **already shaped in this tree**: `hep_width` in
  `../threads/packing-arena/cirinhep-2-optimal/Proof.lean` (a `sorry`) is the heptagon's
  support-function step, with `Nvec`, `Vvec`, the `cos(π/7)` decimal box and the seven-index recursion
  `Nvec (j+2) = 2c • Nvec (j+1) − Nvec j` pinned.
* It **earns**: `best.trivial` absent, `best.proved` absent, `best.fills` absent,
  `credits.first_lean_proof` null everywhere; the recorded lower bound is Graham's
  `2.076521396572`, so a lower bound at `r + R` gains **5.2 %** and beats the area bound by 44 %.

### The theorem statement

Verbatim from the thread's `statement.lean` (generated by `python3 -m packing_verify.lean hepincir 2
lower_bound --value "2*sin(pi/7)*cos(pi/7)+4*sin(pi/7)*cos(pi/7)*cos(pi/7)"`, so the preamble is the
judge's):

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
      {s : ℝ | Nonempty (Packing 2 (RegularPolygon 7 1) (Circle (Real.toNNReal s)))}
      (2 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) + 4 * (Real.sin (Real.pi / 7)) * (Real.cos (Real.pi / 7)) * (Real.cos (Real.pi / 7))) := by
  sorry
```

The value is `r + R` in disguise: `r = 1/(2 tan(π/7))`, `R = 1/(2 sin(π/7))`, and
`r + R = (1 + cos(π/7)) / (2 sin(π/7))`, which `compare_values` matches to the statement's
expression to 0 ulp. `Circle` and `RegularPolygon` (both **open**: `<` on the last coordinate) are the
shapes the `cirincir/2` and `cirinpen/2` proofs already use, so no definition is new.

### The arrangement (equality case, for the `optimal` form)

The record's own certificate is an equality case of the separation, and it is worth knowing that it
is *not* the arrangement below — the certificate puts the two centres at `(±r, 0)` (distance
`2r = 2.0765`, less than `2R`, so the pieces nest) and turns the second by
`τ = −8sin(π/7)/7 + 12sin(π/7)cos(π/7)/7 − 8sin(π/7)cos²(π/7)/7 ≈ −0.2282` rad. It is checked
valid by the arena's own `check_certificate` (side `2.1906431337674115`, `valid: true`), which is an
independent confirmation of the record value. The plan uses the **shared-side** arrangement instead,
because it needs no turn and its containment is a seven-vertex check:

* One heptagon with the side from `(0, −1/2)` to `(0, 1/2)` on the `y` axis and its opposite vertex
  at `(r + R, 0)`;
* the other its point reflection through the origin, same side, opposite vertex `(−(r + R), 0)`.

All seven vertices of the first piece, and their distances from the centre of the disk (the second
piece mirrors them, so the list is the same): `(0, ±1/2)` at `0.5`, `(0.7818, ±1.1235)` at
`1.368754836`, `(1.7568, ±0.9010)` at `1.974322282`, and the far vertex `(r + R, 0)` at
`2.190643134`. The pair at `1.9743` is easy to forget: it is the *second* farthest pair, not the
`1.3688` one, and a containment argument that checks only the two extreme radii would be
incomplete. Every vertex other than the far one is strictly nearer than `r + R`, and the far one is
a vertex of an **open** polygon, so the two open heptagons lie strictly inside the open disk of
radius `r + R`; they are disjoint because they lie on opposite sides of the shared line `x = 0`.

### The one hard lemma

```lean
/-- The width of the unit regular heptagon is at least `r + R` in every direction; `r + R` is
the width across a side (inradius plus circumradius). -/
lemma heptagon_width (u : ℝ²) (hu : ‖u‖ = 1) :
    1 / (2 * Real.tan (Real.pi / 7)) + 1 / (2 * Real.sin (Real.pi / 7))
      ≤ (⨆ p ∈ RegularPolygon 7 1, ⟪u, p⟫) - (⨅ p ∈ RegularPolygon 7 1, ⟪u, p⟫)
```

This is **`pent_width`'s structure with `k = 7`**, and the top of the support-function step is already
written down: `hep_width` in `cirinhep-2-optimal/Proof.lean` states, for a unit `u` and `x` in the
eroded heptagon of inradius `rho`,

```lean
theorem hep_width {rho : ℝ} {u x : ℝ²} (hu : dot u u = 1)
    (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho) :
    ∃ j : Fin 7, (∀ i : Fin 7, dot u (Vvec i) ≤ dot u (Vvec j)) ∧
      Real.cos (Real.pi / 7) * dot u x ≤ rho * dot u (Vvec j)
```

(itself the pentagon's `pent_width` with the fifth-root recursion replaced by the seventh-root one).
The new content is only the **two-sided combination**: with `h(u)` and `h(−u)` the two support bounds,

```
width(u) = h(u) + h(−u)  ≥  (r + R),      since cos(π/7) * u·x ≤ r * u·V_j and the mirror.
```

Then `3` (below) turns `width ≥ r + R` into `s ≥ r + R`. The reduction "an extreme point of
`⟪u, ·⟫` over `RegularPolygon` is one of its seven vertices" is the `sorry` inside `hep_width`; seven
indices, the recursion, and the pinned cubic `8c³ − 4c² − 4c + 1 = 0` — all already in that file.

The separating-line step (**not** the hard lemma, and not a `sorry`): from `P.disjoint`, the two
images are disjoint compact convex sets, so Mathlib's separation theorem gives a unit `u` whose
projections are disjoint; both projections sit in `[−s, s]`, so `2s ≥ width(K1,u) + width(K2,u)`.

### Why no strip argument can shortcut it

Three independent reasons, measured:

1. **The second piece is not a translate.** `value(2) − value(1) = (r+R) − R = r = 1.038261`, which is
   `0.4740` of the piece's smallest width `r + R` — well below `1`. A `W` (strip/translate) case would
   have the second piece a full width away (`octintri/2` reads exactly `1.0000`); here the pieces share
   a side and the second costs only the *inradius* `r`, not the width `r+R`. That is the signature of a
   genuine interlocking, and the equality case in §"The arrangement" is the interlock.
2. **There is no container shape to exploit.** The container is a disk: convex, constant width `2s`,
   no corner, no arm, no notch, no `2:1` elongation. `S`, `P` and `F` all fail: one heptagon in a disk
   already costs `R = 1.152382`, the pair costs `R + r`, and the excess is `0.3688 > 0`, so the gap is
   not the shape factor either.
3. **The area bound is far away.** `ratio = value / s_area = 2.190643 / 1.520993 = 1.4403`; the pieces
   fill only `(1/1.4403)² ≈ 48 %` of the disk by area, so no counting or area argument reaches the
   value. And the width bound is not a shortcut that falls short: it **equals** the record value to the
   last digit, so it is the sharp statement, and the only equality case is the shared-side
   arrangement. A strip bound would have to produce `r + R` from a translate; a translate costs the
   full width and predicts `R + (r + R) = 3.343`, which is 1.53× the true value.

## The runner-up, kept on the books

**`hepinoct/2`** — two heptagons in an octagon — has the same exact width bound,
`2 (r + R) sin(π/8) = 1.6766456670342`, and the record's value is `1.676645667035`; it is the second
free win, and the plan is identical with `pent_width`-at-`u`/`−u` replaced by `hep_width` at `u`/`−u`
and one `sin(π/8)` factor. Its only wrinkle is that the record's value is a **twelve-digit decimal**
(≈ `7e-13` above the exact expression), so an `optimal` statement must name the exact value and any
comparison against the record be read with that in mind; `hepincir/2` has no such wrinkle, which is
why it is the pick.

## Checked again on the staging tree (second shift, 2026-12-27)

The decision above was re-derived from the tarball rather than trusted, and two things in it were
wrong and are now fixed (the vertex list, and a "twice" that is 1.53×). What was reproduced:

* `python3 labs/classify.py` → **35 904 / 4 796 / 24 858 / 6 250**, with the `n = 2` needles at 15 and
  the two exact width cases `hepincir/2`, `hepinoct/2`. The script now prints a **per-family
  accounting** and takes `--csv FILE` (one row per unproved case: value, area bound, ratio, bucket,
  reason), so every case's placement is auditable and the buckets provably add up to the 35 904.
* the three area-tight sub-rules, separately: `fills` **534**, `trivial` **4 262**, `ratio 1`
  **0** — the numeric ratio rule never fires on its own, `trivial` already covers it.
* the strip flags, against the independent counts in `labs/needles.md`: `F` only 13 148, `SF` 6 440,
  `PF` 3 235, `SPF` 880, `S` 650, `SP` 484, `P` 20, `W` 1. Exact agreement.
* `statement.lean` is **byte-identical** to
  `python3 -m packing_verify.lean hepincir 2 lower_bound --value "2*sin(pi/7)*cos(pi/7)+4*sin(pi/7)*cos(pi/7)*cos(pi/7)"`
  in the arena checkout, `diff` clean — the statement is the judge's own text, preamble included.
* the record, read live at `https://packingarena.pages.dev/data/records/hepincir/2.json`, is
  identical to the tarball: value the exact expression, `trivial`/`proved`/`fills` absent,
  `credits.lower_bound` Graham's `2.076521396572`, `first_lean_proof` null.
* the record's certificate passes the arena's `check_certificate` (valid, side
  `2.1906431337674115`).
* `packing_verify.deposits.check_contribution` on the `lower_bound` payload
  (`kind = "lower_bound"`, `bound` the exact expression) reports the certificate as its **only**
  missing object — no complaint about the case, the kind or the bound.
* the arithmetic, at 60 digits with `mpmath`: the statement value is `r + R` to `2e-16`;
  `wmin(heptagon) = r + R = 2.1906431337674115` (so `2r = 2.076521396572` is the *credited* bound,
  not a width); `wmax(heptagon) = 2R cos(π/14) = 2.2469796037`, so `hepinhep/2`'s width bound is
  `1.9498558244`, **2.507 % short** of its value `2`; `hepinoct/2`'s is
  `2(r + R) · sin(π/8) = 1.676645667034259` (the octagon's maximum width is `1/sin(π/8)`), and the
  record's twelve-digit `1.676645667035` is
  `7.4e-13` **above** it (so an `optimal` statement for the runner-up must name the exact value).
* the shared-side arrangement, checked in double precision: vertex radii `0.5, 1.368754836,
  1.974322282, 2.190643134` and the two pieces' interiors **do not overlap** (separating-axis test),
  with the largest radius equal to `r + R`.

## Next actions

1. `hepincir/2`: write `Proof.lean` from `statement.lean` (keep the module header and definitions,
   add `public import Mathlib.Tactic`); port `pent_width`'s helpers `Nvec`/`Vvec`/`dotN*`/`dotV`
   from `cirinpen-2-optimal`, take the pinned `cos(π/7)` block from `cirinhep-2-optimal`, close
   `hep_width`, combine it with its `−u` twin into `heptagon_width`, add the separating-line step and
   the `lowerBounds` statement, `lake env lean`, `#print axioms`, then `tools/judge_lean.py … lower_bound
   --value "..."`, then deposit as `lower_bound`.
2. `hepinoct/2`: the same lower bound at `(1+cos(π/7)) sin(π/8) / sin(π/7)`, after (1) compiles.
3. The corner-needing needles (`squinpen/2`, `hexinpen/2`, `peninhep/2`, `hepintri/2`) wait for a
   corner lemma — `peninhep/2` is only 0.76 % short of the width bound and is the cheapest of them.

## What closed, and what did not

**Closed: the decision.** Every one of the 35 904 unproved cases is classified (4 796 area-tight,
24 858 strip-explained, 6 250 needle), and the single best needle is named with its statement,
arrangement, hard lemma and a no-strip-shortcut argument. **Closed, second shift:** the decision is
re-derived from the tarball and the live record, the statement is the judge's own text byte for
byte, the record's certificate validates, the classification is total (the per-family accounting
adds up), and the two numbers that were wrong — the incomplete vertex list and "twice the true
value" — are corrected above.

**Not closed: the proof.** This is a planning step: no `Proof.lean` exists, so there is **no
`#print axioms` line and no judge result** for `hepincir/2`; the thread stays `status = "draft"` with
`verify.proofs = []`, `submit.status = "none"` and nothing submitted. The next session's first
measurable goal is a compiling `heptagon_width` whose `#print axioms` is exactly
`[propext, Classical.choice, Quot.sound]`.
