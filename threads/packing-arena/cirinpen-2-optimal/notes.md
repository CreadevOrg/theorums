# cirinpen/2: two unit circles in a regular pentagon

Arena value: `sqrt(5) + 2 sqrt(5 - 2 sqrt(5)) - 1 = 2.68915303351051`. The record carries
`trivial: true`, `found: false`, `proved: none`.

## The bound

`RegularPolygon 5 s` has inradius `r = s / (2 tan(pi/5))` and its five sides have outward normals
`n_i = (cos 2 pi i/5, sin 2 pi i/5)`.

Eroding by the unit disk (same argument as cirinhex/2, side by side): a centre `c` of a unit circle
inside the pentagon satisfies `n_i . c + 1 <= r` for every `i`, so both centres lie in the eroded
pentagon `P = {n_i . x <= rho}` with `rho = r - 1`.

`P` is the regular pentagon with inradius `rho`, circumradius `R = rho / cos(pi/5)`, vertices
`R v_j`. The bound on the two centres is the **diameter** of `P`, and for a pentagon the diagonal of
`P` beats its width in the vertex direction, so the half-plane relaxation of the hexagon proof is not
enough here (it gives `2.472 rho > 2.351 rho` and would only prove `s >= 2.6287`). Use the support
function instead. For a unit `u` and `x, y` in `P`,

`|x - y| = u . (x - y) <= h_P(u) + h_P(-u) = R (max_j v_j . u - min_j v_j . u)`

since the support function of a polygon is the max over its vertices. The five numbers `v_j . u` are
`cos` of five angles spaced `72` degrees apart, so the nearest vertex to `u` is at most `36` degrees
away and the nearest to `-u` likewise; writing those two angles as `alpha` and `beta` with
`alpha + beta = 180 - 72k` for some `k` and both at most `36` degrees,

`cos alpha + cos beta = 2 cos((alpha+beta)/2) cos((alpha-beta)/2) <= 2 cos 18`,

the last step because `(alpha+beta)/2 >= 18` degrees and `|alpha-beta| <= 36` degrees. Hence

`|x - y| <= 2 R cos(pi/10) = 2 (r - 1) sin(2 pi/5)/cos(pi/5)`,

and `|x - y| >= 2` gives `r >= 1 + cos(pi/5)/sin(2 pi/5)`, that is

`s >= 2 tan(pi/5) (1 + cos(pi/5)/sin(2 pi/5)) = 2.68915303351051`,

which is algebraically `sqrt(5) + 2 sqrt(5 - 2 sqrt(5)) - 1`.

Checked numerically: `2 tan(pi/5)(1 + cos(pi/5)/sin(2 pi/5)) = 2.6891530335105114`, and the record's
closed form evaluates to the same number to the last digit. The maximum over `u` of the spread
`max_j v_j . u - min_j v_j . u` divided by `2 sin(2 pi/5)` is `1.0000000000000002` on a grid of
7200 directions, so the width step is sharp.

## The arrangement

Two centres at the ends of a diagonal of the eroded pentagon, that is at the vertices between sides
`(0,1)` and `(2,3)`:

* `c_0 = (rho, rho tan(pi/5)) = (0.8506510213, 0.6180339887)`  (the golden ratio in the second slot)
* `c_1 = -(rho / cos(pi/5), 0) = (-1.0514622242, 0)`

`|c_1 - c_0| = 2.0` exactly, and the margins `r - n_i . c` are `1, 1, 2.1756, 2.9021, 2.1756` for
`c_0` and `1, 1, 2.1756, 2.9021, 2.1756` rotated for `c_1`: each centre is exactly one inside two
sides and more than one inside the rest.

## Lean plan

1. `pent_support`: `s / (2 * Real.tan (Real.pi / 5))` and the five trig values at `2 pi i/5`, which
   need `cos(pi/5) = (1 + sqrt 5)/4` and `sin(2 pi/5) = sqrt(10 + 2 sqrt(5))/4` (check which of these
   Mathlib already has; `Real.cos_pi_div_five` may exist).
2. `pent_erode` and `pent_five`, as in cirinhex/2, but with the support-function step:
   for a unit `u`, `|x - y| <= R (max_j v_j . u - min_j v_j . u)`, then the five-value spread bound.
   The spread bound is the new work: for each of the ten sectors of `u`, one `cos(a) + cos(b)` with
   `a + b = pi - k pi/5`.
3. `pent_diameter`: `|x - y| <= 2 (r - 1) sin(2 pi/5)/cos(pi/5)` for `x, y` in the eroded pentagon.
4. The arrangement and the closing algebra, as in cirinhex/2 (`div_le_iff_0` for dividing by the
   irrational).

## Lean state (2026-12-27, later)

`progress.lean` checks clean against Lean 4 + this Mathlib. It holds the challenge head, then

* `sq5`, `pos5`, `psin36`, `pcos72`, `psin72`: the four radical facts — Mathlib has
  `cos_pi_div_five` but no `sin_pi_div_five`;
* the shared helpers `pt`, `dist_sq_eq`, `image_circle_one` (verbatim from the cirinhex/2 work);
* **`polygon_erode`, for any `k`**: a centre is one inside every side of `RegularPolygon k s`.
  This is the general version of the hexagon's `hex_erode` and works for every regular polygon —
  the reusable piece for the whole sweep;
* twelve-to-ten trig values `pc0 … ps4` at `2 pi i / 5`, and `pent_five`: the five sides with the
  margin of one taken off, in radicals.

Still open: the width bound. For the pentagon the five constraints are one-sided, so the strip
relaxation `|n_i . d| <= 2 rho` is *false* for the true arrangement (`d = c_1 - c_0` has
`|n_0 . d| = 1.90 > 2 rho = 1.70`), which is exactly why the hexagon trick does not port. The route
is the support function: for a unit `u`,
`u . (x - y) <= max_j u . (R' v_j) - min_k u . (R' v_k)`, and the spread of five cosines 72 degrees
apart is at most `2 sin(2 pi/5)` because `(v_i - v_j) . u <= |v_i - v_j| <= 2 sin(2 pi/5)`
(Cauchy-Schwarz, then the pentagon's longest chord is its diagonal). Two Lean jobs remain for it:
`x in P` implies `u . x <= R' * max_j (v_j . u)` (via the cone of adjacent normals), and the finite
check over the ten vertex pairs.

## The plan after the generic machine

`library/sweep.lean` proves `Nonempty (Packing 2 (Circle 1) S) <-> exists x y in erode S, 2 <= dist x y`
for **any** `S`. So `cirinpen/2` no longer needs any packing bookkeeping: it needs the diameter of the
eroded pentagon. The remaining Lean jobs, in order:

1. `pent_width`: for unit `u` and `x` in the eroded pentagon, `u . x <= R' * (max_j u . (v_j))` where
   `R' = rho / cos 36`; the cone-of-adjacent-normals argument, five sectors.
2. `pent_diameter`: `dist x y <= 2 * R' * sin (2 pi / 5)` from the spread bound
   `(v_i - v_j) . u <= |v_i - v_j| <= 2 sin (2 pi / 5)`.
3. the arrangement at `(rho, 1/(2 cos (pi/5)))` and `(-1/sin (2 pi/5), 0)`, `rho = (1 + sqrt 5) / sqrt (10 + 2 sqrt 5)`,
   each one inside two sides and more than one inside the rest (verified numerically);
4. the closing algebra to `sqrt 5 + 2 * sqrt (5 - 2 * sqrt 5) - 1`.

Note that steps 1 and 2 are exactly the `pent_width`/`pent_diameter` pair, so a single support-function
lemma serves every regular polygon whose `k` is odd, and the heptagon reuses it with `cos (pi/7)`
carried as an opaque constant.

## The certify path

`.github/workflows/certify-cirinpen-2-optimal.yml` runs when `Proof.lean` lands in this folder:
`judge-pin` checks that the judge branch still descends from `b7dd06b0` on Lean `v4.37.1`,
`certify` calls `certify.yml@main` (the only identity the arena accepts a signature under), and
`deposit` puts the certificate in `receipts/cirinpen-2-optimal.certificate.json`, writes
`contribution.json` from the certificate and sends it with `PA_KEY`. The manifest stays
`kind = "theorem"` with `proofs = []` until `Proof.lean` exists; the lane flips it to `lean-proof`
in the same commit.
## Lean state (2026-12-27, finished)

`Proof.lean` is the challenge file verbatim (its header, `Circle`, `RegularPolygon`, `Packing`),
`public import Mathlib.Tactic` added, and then the proof. It compiles with
`lake env lean` against Lean 4.37.1 and Mathlib `v4.37.1`, has no `sorry`, and

    #print axioms SquarePacking.cirinpen_2_optimal
    -- depends on axioms: [propext, Classical.choice, Quot.sound]

The two lemmas the plan left open are done, and the route is a little different from the plan.

**`pent_width`**, in the form `∃ j, (∀ i, u·V i ≤ u·V j) ∧ cos(pi/5) * (u·x) ≤ rho * (u·V j)`
for a unit `u` and `x` in `{n_i · x ≤ rho}`. The plan said "the cone of adjacent normals, five
sectors"; the sectors are never enumerated. What is used instead:

* the two identities `N (j+2) = 2 cos(2pi/5) N (j+1) - N j` and `N (j-1) = 2 cos(2pi/5) N j - N (j+1)`
  (the recursion of the fifth roots, five radical checks);
* `N j + N (j+1) = 2 cos(pi/5) V j`, so that `a + b` is a scalar product with `V j`;
* the cone coefficients `a, b` are the Gram coordinates `a = (X - cY)/(1 - c^2)`,
  `b = (Y - cX)/(1 - c^2)` with `X = u·N j`, `Y = u·N (j+1)`, `c = cos(2pi/5)`. Maximality of
  `u·V j` among the five vertex directions gives `0 ≤ u·(V j - V (j+1)) = (X - cY)/cos(pi/5)`
  and `0 ≤ u·(V j - V (j-1)) = (Y - cX)/cos(pi/5)`, hence `a, b ≥ 0` — no sector is chosen;
* `u = a N j + b N (j+1)` follows from the two scalar products `u·N j = a + cb`, `u·N (j+1) = b + ca`
  and the non-vanishing determinant `N j × N (j+1) = sin(2pi/5)`, so no basis argument is needed;
* `rho ≥ 0` comes from `sum_i N i = 0`: summing the five constraints gives `5 rho ≥ 0`. Without it
  the step `rho * spread ≤ rho * diagonal` is not available.

**`pent_diameter`**: with `u = (y - x)/|y - x|` (unit, because `|y - x| ≥ 2 > 0`), the width bound is
applied to `(u, y)` and to `(-u, x)`; adding gives
`cos(pi/5) * |x - y| ≤ rho * (u·V p - u·V q)`, and `u·(V p - V q) ≤ |V p - V q| ≤ 2 sin(2pi/5)`
(Cauchy–Schwarz in the plane, then the ten vertex pairs). So `rho ≥ cos(pi/5)/(2 sin(2pi/5))`.

**The arrangement** is at `(rho, (sqrt 5 - 1)/2)` and `(-4/sqrt(10 + 2 sqrt 5), 0)`, which is the
same pair the notes recorded: `rho = (1 + sqrt 5)/sqrt(10 + 2 sqrt 5)`, `(sqrt 5 - 1)/2 = 1/(2 cos 36)`,
`4/sqrt(10 + 2 sqrt 5) = 1/sin 72`. All ten side checks are `nlinarith` after `field_simp`, with the
radical facts `2 sqrt(10 - 2 sqrt 5) = (sqrt 5 - 1) sqrt(10 + 2 sqrt 5)` and
`sqrt(10 - 2 sqrt 5) sqrt(10 + 2 sqrt 5) = 4 sqrt 5`.

**What cost the time** (all in the file, all reusable):

* `Real.cos_pi_div_five` exists, `Real.sin_pi_div_five` does not; `psin36`/`psin72` are derived by
  squaring and `Real.sq_sqrt`, and the closing algebra runs on the single new fact
  `2 sqrt(10-2 sqrt5) = (sqrt5 - 1) sqrt(10+2 sqrt5)`.
* A radical product that is a *product of a variable with a square root squared* is out of reach of
  `nlinarith`, which does not multiply a hypothesis by a variable: `field_simp` then `rw` of the
  squared-root lemma, then `nlinarith`. Note that `field_simp` normalises `2 * sqrt 5` to
  `sqrt 5 * 2`, so the rewrite lemma has to be stated in that shape (`sqCv`, `sqAv`, `acv`).
* `fin_cases i` replaces the index by `⟨0, ⋯⟩`, which no lemma stated for `(0 : Fin 5)` matches;
  `show <statement with the literal index>` first, then the rewrites fire. `Fin` addition is
  definitionally trivial (`(4 : Fin 5) + 1 = 0` by `rfl`) but `(j + 1) + 1 = j + 2` is not, so the
  two bridge lemmas `fin_add_two`, `fin_sub_add_one` are proved by `fin_cases … <;> rfl`.
* `dot` written as `u 0 * v 0 + u 1 * v 1` has its arguments the other way round from the
  `RegularPolygon` side, so `dot (Nvec i) q = …` is not definitionally the side condition; one
  `ring` lemma (`dotNvec`) with the division written `/ ((5 : ℕ) : ℝ)` (the shape `RegularPolygon`
  uses) bridges them.
* Cauchy–Schwarz is `abs_real_inner_le_norm` after `dot u v = inner ℝ u v`; the `nlinarith` route
  from `dot² ≤ ‖u‖²‖v‖²` needs `sq_le_sq` and `abs_of_nonneg`, not `nlinarith`.

## The three normal identities, verbatim, and `rho >= 0`

So the method survives even if `Proof.lean` grows a different shape later, here are the four statements
`pent_width` rests on, copied out of the file (they are `lemma NV`, `NA`, `NB`, `Nvec_sum` and
`rho_nonneg` there, and each is proved by `fin_cases j` then `ext k; fin_cases k <;> simp …; nlinarith`
with the radical facts `sq5, sqA, sqC, mul_AC, pos5`):

```lean
/-- Adjacent normals add to twice the cosine of the half angle, times the vertex direction. -/
lemma NV (j : Fin 5) : Nvec j + Nvec (j + 1) = (2 * ((1 + √5) / 4)) • Vvec j

/-- The fifth-root recursion, forwards: the normal two steps ahead. -/
lemma NA (j : Fin 5) : Nvec (j + 2) = (2 * ((√5 - 1) / 4)) • Nvec (j + 1) - Nvec j

/-- The fifth-root recursion, backwards: the normal one step behind. -/
lemma NB (j : Fin 5) : Nvec (j - 1) = (2 * ((√5 - 1) / 4)) • Nvec j - Nvec (j + 1)
```

Here `Nvec i` is the unit outward normal of the side `i` (at angle `2 pi i / 5` from `x`), `Vvec i` the
vertex direction `N i + N (i+1)` normalised by `2 cos(pi/5)` (at the angle between the two sides), and
the scalars are `2 cos(pi/5) = (1 + sqrt 5)/2` and `2 cos(2 pi/5) = (sqrt 5 - 1)/2`. So
`NV` is `N j + N (j+1) = 2 cos(pi/5) V j`, and `NA` is the standard recursion
`N (j+2) = 2 cos(2 pi/5) N (j+1) - N j` of the fifth roots of unity. Nothing else about the pentagon
is trigonometric: the whole support argument runs on these three.

`rho >= 0` is a separate lemma, and it is a genuine step — the width bound is multiplied by `rho`, so
without it `rho * spread ≤ rho * diagonal` does not follow:

```lean
/-- The five normals sum to zero, so the five one-sided constraints imply `0 <= rho`. -/
lemma Nvec_sum (x : ℝ²) : (∑ i : Fin 5, dot (Nvec i) x) = 0

lemma rho_nonneg {rho : ℝ} {x : ℝ²} (hx : ∀ i : Fin 5, dot (Nvec i) x ≤ rho) : 0 ≤ rho := by
  have hsum0 := Nvec_sum x
  have hle : (∑ i : Fin 5, dot (Nvec i) x) ≤ ∑ _i : Fin 5, rho :=
    Finset.sum_le_sum (fun i _ => hx i)
  rw [hsum0, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith
```

In words: `sum_i N i = 0` because the five unit normals are the vertices of a regular pentagon
centred at the origin; summing `n_i · x ≤ rho` over the five sides and dividing by 5 gives `0 ≤ rho`.
`pent_diameter` calls `rho_nonneg hx` before it multiplies the spread by `rho`.

The cone step itself, for the record: with `X = u · N j`, `Y = u · N (j+1)`, `c = cos(2 pi/5)`,
`a = (X - c Y)/(1 - c^2)`, `b = (Y - c X)/(1 - c^2)`, the maximum of `u · V` at `j` gives
`0 <= X - c Y` and `0 <= Y - c X` (via `NV`, `NA`, `NB`), hence `a, b >= 0`, and
`u = a • N j + b • N (j+1)` from `u · N j = a + c b`, `u · N (j+1) = b + c a` and
`det (N j, N (j+1)) = sin(2 pi/5) != 0` (`eq_zero_of_dot_eq_zero`).

## The certify run of 2026-12-27

Pushing `Proof.lean` triggered `certify cirinpen-2-optimal`, run
[52072960417](https://github.com/CreadevOrg/theorums/actions/runs/52072960417) on `b839db1`:

* `judge-pin`: success;
* `certify`: success — the arena's own judge accepted the file and GitHub signed the attestation.
  The verdict in the bundle is `checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean,
  nanoda` for `{circle, pentagon, n = 2}` at `sqrt(5)+2*sqrt(5-2*sqrt(5))-1`. The artifact
  (`cirinpen-2-optimal.certificate.json`, 10597 bytes) is kept here as
  `receipts/cirinpen-2-optimal.certificate.json`;
* `deposit`: failure, twice over and neither about the proof: the repository secret `PA_KEY` is
  empty (`add the Packing Arena account key as the repository secret PA_KEY`), so
  `tools.theorums submit --send` never ran, and the job's receipt-commit push lost a race with the
  other lanes. Nothing was sent to the arena; `submit.status` stays `not-submitted`.

That makes two independent judges that accept the file: this sandbox's `tools/judge_lean.py` and the
workflow's `certify.yml@main` inside GitHub, with the signed bundle as the receipt of the second.

The certify job's own commit (`61eb4b8`, author `theorums`) landed
`receipts/cirinpen-2-optimal.certificate.json` and a filled `contribution.json` on `staging`; the
bytes here were checked identical to it. So the thread is one repository secret away from a deposit:
`PA_KEY` in Settings > Secrets and variables > Actions, then re-run the `deposit` job. Nothing else
is missing.

(The paragraph above ends "one repository secret away from a deposit". With the gate in place
that is no longer so: a `PA_KEY` and a re-run of the `deposit` job would be refused as
`best.trivial`, which is the point of the gate — see below.)
## The submission path (T002), and why this thread is still not submitted

The deposit gate is `projects/packing_arena/deposit.py`; `agent_submit.py` runs it and sends only
what it accepts. Its dry run over this thread, verbatim in `labs/t002-submit-dry-run.md`:

    record   cirinpen/2 ... best = sqrt(5)+2*sqrt(5-2*sqrt(5))-1  (no proof on file, trivial)
    cert     receipts/cirinpen-2-optimal.certificate.json: optimal cirinpen/2 ...
    sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
    sha256   576900b23b9a (the file, 41974 bytes without comments)
    judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
    axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
    payload  contribution.json is the certificate's own case, kind and value
    arena    check_contribution: ok (Lean proof of 41974 bytes, certified on 2026-12-27; ...)
    arena    merge_contribution: would publish 'proof that ... is optimal by CreadevOrg'
    REFUSED  best.trivial: an obvious construction, and nobody is credited for it; ...

`#print axioms SquarePacking.cirinpen_2_optimal` is
`[propext, Classical.choice, Quot.sound]`, and the judge accepted the proof
(`{"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron,
lean4lean, nanoda"}`, `receipts/judge.json`). The certificate is genuine (Sigstore, GitHub owner
lookup included) and the arena would publish it, so the only thing that keeps it out is
`best.trivial`: the record credits nobody for the construction, and a proof of it earns nothing.
That is the repository's rule, not the arena's — five of the eight records that carry a
`best.proved.lean` are `trivial` too. `submit.status` stays `not-submitted`, and nothing was sent.

The gate landed on `staging` in `192f6ad` (the adapter, the live-rules checkout, the CI wiring
and the transcript); this note is the commit after it.

## T013: the deposit path, dry run (2026-12-27)

No proof changed; this is the deposit verdict for the thread, recorded where the proof lives.

* **Record.** `cirinpen/2` is `best.trivial: true` with no `fills`, so `python3 -m tools.deposit cirinpen-2-optimal`
  refuses it: *best.trivial: an obvious construction, and nobody is credited for it; a proof of the
  value earns nothing*. The arena's own `check_contribution` accepts the payload and
  `merge_contribution` would publish it, so the refusal is this repository's rule and the only
  reason nothing is sent.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; the receipt's axiom list is `[propext, Classical.choice, Quot.sound]`
  for `#print axioms SquarePacking.cirinpen_2_optimal`. Not re-run in this session, which had neither toolchain nor Mathlib and
  changed no proof.
* **Certificate.** `receipts/cirinpen-2-optimal.certificate.json` pins `Proof.lean` in CreadevOrg/theorums b839db1ef414, sha256 `576900b23b9a…`.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5 `5778b93d0e1ac5e2095e8af083cdcea4`), the
  theorem exactly once, `grep -c sorry` = 0.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinpen_2_optimal
    -- 'SquarePacking.cirinpen_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinpen 2 optimal Proof.lean --value 'sqrt(5)+2*sqrt(5-2*sqrt(5))-1' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `5778b93d0e1ac5e2095e8af083cdcea4`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `576900b23b9a7baa00a56c91601f4ac199d21569bfa04d1612bd55da0cab8482`):

    #print axioms SquarePacking.cirinpen_2_optimal
    -- 'SquarePacking.cirinpen_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinpen 2 optimal Proof.lean --value='sqrt(5)+2*sqrt(5-2*sqrt(5))-1' --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
