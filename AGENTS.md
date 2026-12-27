# Working in theorums

Read [DEPLOY.md](DEPLOY.md) before changing how the lab runs, and [HUMANS.md](HUMANS.md) before asking a
person for something - it lists what only they can do. The rules that matter most here: never force-push,
a proof that is not pushed does not exist, and one lane stays on the tight rows while the rest hunt
needles.

Each discovery is a thread under `threads/<project>/<id>/`. Everything a machine needs is in
`thread.toml`; everything a person needs is in `notes.md` beside it.

## Start a thread

1. Make the folder; its name is the `id`.
2. Write `notes.md` first: the question, the claim, and what would refute it.
3. Fill `thread.toml`. Pin the tool you check with, by commit, never by branch.
4. Add the artefact (proof, payload, proposal) and the receipt of its check.
5. `python3 -m tools.theorums lint` must pass before you commit.

## Rules

Before proving anything about a case, read its record and check `trivial`, `fills`, `found` and
`proved`. `squintri/1` is `trivial: true` as well, so the whole `n = 1` row is unclaimable however
nice the proof. The local checker `python -m packing_verify` does **not** consult the record (it is
called with `record=None`), so `ok` from it means the file is well formed and certified, not that
the case needs a proof. Issue filed upstream about this. A case with `fills: true` needs no proof and earns nothing, and a case with a name in
`proved` is already taken. The interesting cases are the ones where `proved` is absent.


* Keep claims where they can be read: `claim` in the manifest, the argument in `notes.md`.
* A thread with no receipt is `draft` or `running`. A thread with `status = "verified"` has a
  receipt named in `verify.receipt`.
* Never put a credential in a file. `submit.credential_env` names an environment variable.
* Never submit anything without being asked: `submit` is a dry run unless `--send`.
* A negative result is a result: `status = "abandoned"`, with the reason in `notes.md`.
* Copy nothing from someone else's work into a thread that will be submitted.

## Adding a project

Write `projects/<project>/{check,judge,submit,publish}.py` with `run(folder, manifest, ...)`,
add the project name to `PROJECTS` in `tools/theorums.py`, and document it in its README.

## Environment

`/tmp` is wiped between sessions; install nothing there. `$HOME/.elan` and `/workspace` survive.

The Lean toolchain disappears when the container is rebuilt while `/workspace/checker/lean`
keeps its 7 GB of Mathlib artifacts. Reinstall only the toolchain, not Mathlib:

```sh
curl -sSfL -o elan.tar.gz https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz
tar xzf elan.tar.gz && ./elan-init -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH   # `lake` then fetches leanprover/lean4:v4.37.1
```

Compile a proof with `cp Proof.lean /workspace/checker/lean/X.lean && cd /workspace/checker/lean && lake env lean X.lean`.
Judge it in the background, never in the foreground, because the six checkers take minutes:

```sh
cd /workspace/checker && nohup python3 tools/judge_lean.py squintri 7 lower_bound PROOF \
  --value "sqrt(28/sqrt(3))" --no-sandbox --mathlib /workspace/checker/lean > /workspace/judge.log 2>&1 &
```

`--value` is required for `lower_bound` (the statement is not the record's), and optional for
`arrangement` and `optimal`.

## Lean traps found so far

* `linarith` cannot use a term like `s / (2 * √3)` directly: it is a product of two atoms, so any
  goal or hypothesis containing it is nonlinear. Introduce `r` with `set r := ... with hr` and
  keep everything in terms of `r`; `hr` itself is fine to leave in context. `clear_value r` is
  the thing that breaks it, because it disconnects the goal from the value.
* `norm_num at h` on a real inequality whose left side is a `ℕ` cast can silently turn `h` into a
  `ℕ` statement. State the real form with `have h' : (x : ℝ) < n := by exact_mod_cast h`.
* `lt_of_mul_lt_mul_right h (le_of_lt hpos)` is the way to divide an inequality by an atom
  (`mul_lt_mul_right` asks for `MulLeftStrictMono` and fails).
* `!₂[x, y]` is a `WithLp`, so its coordinates do not reduce on their own. After a rewrite with
  `mem_shift_square`, add `simp only [Matrix.cons_val_zero, Matrix.cons_val_one]`.
* Boundary points need a limit: to get a bound at the edge of a square, evaluate at distance `d`
  inside and take `d → 0` (`le_of_forall_pos_le_add`, or `by_contra` with an explicit `min`).
* `Real.sqrt_lt'` is an `↔`; for `√3 < 2` use `nlinarith [Real.sq_sqrt ..., Real.sqrt_pos.2 ...]`.

## What the judge refuses that `lake env lean` accepts

The judge compiles the proof in its own project, with its own Mathlib at `/opt/mathlib`, and then
compares the constants it uses against the challenge. A proof can pass here and be refused there.
Four things cost a run each on `cirinsqu/2`:

* **Take the challenge's definitions verbatim.** `packing_verify.lean.challenge(family, n, kind,
  value)` is the text the judge compares against; copy its definitions, in its order, docs and all.
  Textually identical definitions still failed the constant comparison until the file was the
  challenge's own preamble plus `Mathlib.Tactic`.
* **No `import Mathlib`.** The judge's filesystem is read-only and the whole library would rebuild.
  Import the modules used; `Mathlib.Tactic` is fine.
* **No `subst`, no unused implicits.** `subst` elaborated to a synthetic `sorry` in the judge and
  was refused. A `{s : Set ℝ²}` parameter that the type never mentions could not be synthesized
  there, though it was left unassigned here.
* **Do not `simpa` an isometry application.** Copy the certified pattern: `def shift`, then
  `shift_apply` from `IsometryEquiv.addRight_apply`, then `rw`.
* `dist_midpoint_left` lives in `Mathlib.Analysis.Normed.Affine.AddTorsor`; it is not in scope from
  the basic imports.
* `linarith` in the judge does not derive `√2 ≥ 0`; pass `Real.sqrt_nonneg 2` explicitly.

The toolchain is installed under `/workspace/.elan` (`export PATH=/workspace/.elan/bin:$PATH`),
because `$HOME` was wiped once. `/workspace/checker/lean` has the prebuilt Mathlib oleans, so
`lake env lean Proof.lean` there is representative — but the judge is the verdict.

## Layout: labs is internal, docs is public

`docs/` holds finished, public material: the proofs, and the decision records. `labs/` holds the
working material: plans, the PRD, scoping notes, the survey, the scripts, work in progress, and
`labs/backlog.md`, which is the queue. Anything a stranger could read as a result belongs in
`docs/`; anything that is process, or unfinished, belongs in `labs/`.

## Choosing a target in the arena

3944 cases, 3186 non-trivial and unproved, but the open ones are all exotic shapes. `cirinsqu` and
`squinsqu` are proved for every n, `squintri` up to n = 7, and the rest of the classical families
similarly. The `trivial` flag means "no attribution on Friedman's page", so those cases earn
nothing. `labs/target-selection.md` has the survey and the bounds that exist; none of them matches
an open record.

## Lean: what the judge does and does not allow

`push_neg` is deprecated in this Mathlib; write `push Not at h` or the proof carries a warning.
`open Set` is needed for `mem_ofPred_eq`. The midpoint lemmas (`dist_midpoint_left`) and
`IsometryEquiv.addRight` need `Mathlib.Analysis.Normed.Affine.AddTorsor` imported at the top. A
lower bound needs no `shift`, only the isometry property of the embeddings it is given.

For a disk container the delicate step is that the container is open: from `‖c‖ + t < R` for every
`t < 1` conclude `‖c‖ + 1 ≤ R`; `centre_far_from_border` in `cirincir-2-lower-bound/Proof.lean` is
the pattern, and it is reused for three circles.

## The arena's solver fills packings; we do proofs

On 25 December 2026 the 178 cases that had a lower bound and no packing were rechecked one by one
against the live site: all 178 had a certificate by then, added within a day or two of the census.
A packing deposit for `dominhep/6` came back `PT409: the record of this case is 2.075325527557: this
packing is not smaller, and brings nothing`. So: read the live record
(`/data/records/<family>/<n>.json`), never the copy in the checker tarball, and prefer the lanes a
solver cannot reach: Lean proofs of optimality and of lower bounds.

## Depositing with the agent key

`PA_KEY` is a `pa_...` key made on https://packingarena.pages.dev/account/ ; it can only send
submissions. Keep it out of the repository: write it to a file and pass `PA_KEY_FILE`.
`python3 -m tools.theorums submit <thread> [--send]` goes through
`projects/packing_arena/agent_submit.py` to the Supabase `agent_submit` RPC and leaves
`receipts/submission.json` with the id. `agent_submissions` on the same RPC lists what was sent,
with its `report` and `review_note`.

The certificate for a thread is an artifact of the certify run, named
`<thread>.certificate.json` with the dash turned into an underscore. A download of it comes back as
the bundle itself, not as a zip, so write the bytes to a `.json` and put them in `certificate`
unchanged. Status is read back through `agent_submissions`, which needs no more than the key; a
select on `submissions` is refused.

A lower bound is credited only if it beats `credits.lower_bound` by more than 1e-6 (and the area
bound). `cirincir/2` had 1.7071 on file, carried over from `cirinsqu/2`, so 2 was new even though
the record already gave the value.

Two deposits were declined before this, both rightly: `taninsqu/8` because the pieces fill the
container (`best.fills`), and `squareintri/7` because the record is already proved optimal and the
bound follows from the areas alone. Read `best.fills` and `best.proved` before writing a proof.

## The certificate path in CI

Each thread has one workflow, `.github/workflows/certify-<id>.yml`, with three jobs. `judge-pin`
asks first whether `Proof.lean` exists (a run with none is a green no-op), then whether the judge is
the pinned one; `certify` is the reusable `certify.yml`; and `deposit` (`.github/actions/deposit`),
which runs only when the certificate was signed, puts it in the thread's
`receipts/<id>.certificate.json`, writes `contribution.json` from the certificate's own claim — so
the value, case and kind are the certified ones — and sends it through the `agent_submit` adapter
with `PA_KEY` from the repository secret.

`uses:` must stay `certify.yml@main`. The arena's `check_signature` accepts one identity,
`…/certify.yml@refs/heads/main`, and a reusable workflow called at a commit is signed under that
commit, so a SHA pin buys a certificate the site refuses. The commit pin is enforced instead by
`judge-pin`, which fails unless the judge's `main` descends from `b7dd06b0…` and still carries
`leanprover/lean4:v4.37.1`. The pinned *data* snapshot is also older than three of the `cirin*/1`
records (`cirincross/1`, `cirint/1`, `cirinhep/1`), so a judge at the pin would refuse those cases
outright: read the live record, and certify with the branch.

## Two pigeonholes that carried the circle cases

`cirincir/6` and `cirincir/7` (both `3`) needed the angular pigeonhole, and the way to formalise it
without sorting is to bucket: `Nat.floor` of `n·θ/2π` puts the angles in `[0, 2π)` into the `n`
half-open sectors of width `w = 2π/n`. Two in one sector are within `w`. Otherwise the bucket map is
injective, hence a permutation of `Fin n`, and its inverse reindexes the angles by sector; then
`G : ℕ → ℝ` (the angle of the centre in sector `k`, padded past `n`) has nonnegative successive
differences, `Finset.sum_range_sub` gives `Σ (G(k+1) - G(k)) = G(n-1) - G(0)`, and adding the
wrapping gap `G(0) + 2π - G(n-1)` gives `2π` exactly. `Finset.sum_lt_sum_of_nonempty` on the `n`
gaps is the pigeonhole itself. The wrapping case is handled by `Real.cos_two_pi_sub`.

`circle_six` turns that into geometry: with `Complex.arg`, `Complex.norm_mul_cos_arg` and
`Complex.norm_mul_sin_arg`, the inner product of two centres is `r·s·cos (a - b)`, so an angle of at
most `π/3` gives `dist² ≤ r² + s² - r·s ≤ ρ²` (the last step needs the three products
`(ρ-r)(ρ-s)`, `r(ρ-r)`, `s(ρ-s)` as `nlinarith` hints). A centre at the origin is a separate case:
everything else is then two away, so `ρ ≥ 2` immediately.

`cirintan/3` (`4 + √2`) needed the other pigeonhole: for three centres in the eroded right triangle,
`x - y` lies in `[-L, L]`, and three numbers in an interval of length `2L` have two within `L` of
each other (two share a sign), so one pair has
`d² = ((Δ(x+y))² + (Δ(x-y))²)/2 ≤ L²`. A *pair* alone only gives `L ≥ √2` via `|Δx| + |Δy| ≤ 2L` —
do not try to prove the two-centre version, it is false.

The `n ≤ 6` case of the same argument, with the corner `(ρ, ρ)` of `[0, ρ]²` binding because
`cos(2π/n) ≤ 1/2`, gives `ρ ≥ 1/sin(π/n)` — the exact values of `cirincir/4`, `/5` and `/6`. The
identity `2ρ²(1-c) - (r²+s²-2rsc) = (ρ²-r²) + (ρ²-s²) - 2c(ρ²-rs)` is the one that goes through
`nlinarith`: write the difference, not the maximum over the square.

A paper proof is not a Lean proof: 656 of the arena's cases carry `best.proved` with no `lean`
field, and only a proof earns `first_lean_proof`. `best.proved` is where the proof lives (not
`credits.proved`), so read `best.proved`, `best.trivial` (trivial cases earn nothing) and
`credits.lower_bound` before choosing a target. The whole dataset is in one tarball:
`https://codeload.github.com/Darkstorme697/PackingArena-Verify/tar.gz/refs/heads/main`, under
`data/records/<family>/<n>.json`.

## Check the file, not the exit code

`lake env lean` exits 0 on a file that is missing the theorem. Twice now a proof file was written
through a shell heredoc, the heredoc silently truncated before the last lemma, and the compile
"passed" on the file without the theorem; the certify run then failed with `the theorem is missing
from the proof`, which is `judge_lean.py`'s `export_solution` step (a compile failure says `the proof
does not compile` instead). Before pushing, grep for the theorem name and count the `sorry`s:

    grep -c "^theorem <name>" Proof.lean && grep -c sorry Proof.lean

Prefer writing proof files with the file editor over `cat >>` with a heredoc: the heredoc loses
content and reports nothing.

## The five-in-a-triangle template

`cirintri/5` and `/6` (side `4 + 2√3`) are the second family proved by the same three steps, and the
shape recurs whenever the target is "how many unit disks fit in a triangle":

1. Erode. A centre of a packed unit disk is at least one from each side, so in terms of the three
   side distances `D i` the centres live in the inner triangle and `D 0 + D 1 + D 2 = 3M` is a
   constant (`M` the inner inradius). Write that as a lemma once and reuse it everywhere; do the
   whole rest of the argument in the `D i` coordinates, since `RegularPolygon` membership is
   trigonometric and painful.
2. Pigeonhole on the medial subdivision. `n + 1` centres in `n²` pieces of side `s/n` give a pair
   with `|D i p − D i q| ≤ s/n` for every `i`; for five (or six) the four pieces are
   `D i ≥ 3M/2` (corner `i`) and `D i ≤ 3M/2` for all `i` (middle). Five is the first count that
   needs four pieces, and `4 + 2√3` is exactly the value that makes the diagonal `√3 M = 2` tight.
3. Convert the `D`-differences to a distance. With `a = ΔD 1`, `b = ΔD 2` one has
   `d² = (4/3)(a² + ab + b²)` on the hexagon `|a|, |b|, |a+b| ≤ s/n`, where the maximum `s²/3` is
   at a vertex. `core` in `Triangle56base.lean` is that quadratic lemma.

The 5- and 6-circle arrangements share one shape: three circles in the right column at `x = 2/√3`,
two at `x = −1/√3`, and (for six) one at the left vertex `x = −4/√3`. Coordinates of the form
`a/√3` keep every check a `field_simp; nlinarith [√3² = 3]`.

## Lean edges that cost an hour each

* `fin_cases` on `Fin 3` rewrites the index into `(fun i => i) ⟨0, ⋯⟩`, and `rw`/`linarith` will not
  see through the eta redex: put `change |D s 0 p - D s 0 q| ≤ ...` after it.
* `nlinarith` cannot multiply an equation by a variable when the equation is a sum of squares:
  from `ux ^ 2 + uy ^ 2 = 1` it will not get `t * ux ^ 2 + t * uy ^ 2 = t`. Do
  `rw [← mul_add, h, mul_one]`.
* Statements about `RegularPolygon` membership come with `((i : ℕ) : ℝ)` casts into `Real.cos` and
  `↑(3 : ℕ)` in the denominator. State any conversion lemma in exactly that shape, or the `rw` fails
  with "did not find an occurrence of the pattern". `E_pos_of_mem` / `mem_of_E` in
  `Triangle56base.lean` are the pair that works.
* A pigeonhole on a `Fin 4` classification is easiest as a *disjunction lemma* (`bucket_cases`), not
  as lemmas about the function's values: `simp only [bucket, if_pos h]` leaves a remaining `if`.

## The contribution payload has a closed key set

`packing_verify/deposits.py` allows exactly `format`, `case`, `kind`, `value`, `bound`,
`certificate`, `paper`; the CI lint fails on anything else (an earlier extra `verify: {workflow,
run}` key turned the lint red for four commits). Workflow and run ids belong in `receipts/`. Check a
payload locally before pushing:

    cd /workspace/arena_head/PackingArena-Verify-main && python3 -c "import json,sys; \
      sys.path.insert(0,'.'); from packing_verify.deposits import check_contribution; \
      print(check_contribution(json.load(open('<payload>'))).errors)"

`certificates.check_signature(bundle)` verifies the Sigstore bundle offline apart from the GitHub
owner lookup, which needs `GH_TOKEN` and `pip install sigstore`; it returns `None` on success.
Bundles come from `gh api /repos/CreadevOrg/theorums/attestations/sha256:<digest>`, which lists one
attestation per certify run — pick by decoding `verificationMaterial.certificate.rawBytes` and
looking for `certify-<thread>.yml`, not by position.

## The square template

`cirinsqu/2` and `/5` (side `2 + √2` and `2 + 2√2`) are the third family on the same three steps, and
the cheapest to formalise so far: the container is a product of intervals, so everything can be done
in coordinates.

1. Erode. A centre of a packed unit disk is at least one from each side, so with `L = s − 2` the
   centres lie in the closed square `[0, L]²` (`Square` is open, so the closed bounds come from the
   four unit shifts `c ± (1,0)`, `c ± (0,1)` being in the square — `shift_mem` in `Squarepack.lean`).
2. Pigeonhole on the quadrants. `n + 1` centres in the `4` quadrants of side `L/2` give a pair with
   both differences at most `L/2`, so `d² ≤ L²/2`; `d ≥ 2` gives `L ≥ 2√2`. For two centres nothing
   is cut: the diagonal gives `d ≤ L√2`.
3. The arrangements are the diagonal and the four corners plus the middle.

Two centres is the smallest case with a non-trivial value, and `cirinsqu/5` is the smallest case where
the four-quadrant pigeonhole is sharp. `cirinsqu/4 = 4` and `cirinsqu/9 = 6` are *not* reachable this
way: four centres fill four quadrants, and nine points in a square need the sharp `1/3` constant,
which is a case analysis rather than a pigeonhole.

## Lean edges, second batch

* `dist_nonneg` is a *value*, not a function: `nlinarith [dist_nonneg p q]` fails. Write
  `have hnnd : (0:ℝ) ≤ dist p q := dist_nonneg`.
* `pow_le_pow_left` in this Mathlib takes the exponent differently; `sq_le_sq` is the safe route:
  `rw [sq_le_sq, abs_of_nonneg hM]; exact h` (`sq_le_sq_of_abs_le` in `Squarepack.lean`).
* A classification built with `set b : Fin n → Bool := … with hb` has to be unfolded with
  `simpa only [hb] using …` before it can be compared with the proposition it was made from; `Bool`
  values are `decide (p)` so the equality you get is an equality of `decide`s, not of propositions.
  Prefer a `Fin 4` classification with an `iff` lemma (`quad_iff`) over a pair of `Bool`s.
* `simp [f] <;> linarith` fails with "no goals to be solved" when `simp` closes a goal; use
  `refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f] <;> try linarith`.

## The right triangle, and the trap of the module header

`cirintan/1` (legs `2 + √2`) is one centre: at least one from both legs and `√2` from the
hypotenuse, so `2 ≤ leg − √2`. Two things did not work on the first try, both about the *file*, not
the mathematics:

* **The challenge file is the file.** Since Lean 4.37 the challenge writes `module`,
  `public import …` and `@[expose] public section`. Definitions written outside that section do not
  carry `@[expose]`, and `lake comparator` then says `Const does not match between challenge and
  target 'SquarePacking.Tan'` even though the bodies are the same text. Start the proof file from
  the challenge file verbatim: keep its header and definitions, add imports and lemmas after them.
  `#print Foo` with `set_option pp.all true` on both files must give the same output.
* **`lean file.lean` is not `lake build`.** Elaborating a file does not compile its definitions, so a
  plain `def pt` depending on `Real.instRCLike` passes locally and fails in the judge with "failed to
  compile definition, consider marking it as 'noncomputable'". Mark coordinate helpers
  `noncomputable def`, or put them in a `noncomputable section`.

The older threads (`Tri56pack.lean`, `Squarepack.lean`) predate the `module` header; new proofs
should copy the challenge, as `cirintan-1-optimal/Proof.lean` now does.

## Where the remaining needles are

After ten rounds, every easy cast is done. What is left, measured against
`PackingArena-Verify-main/data` on 2026-12-23:

* `trivial` in a record is the area bound. Every case whose value makes
  `n · area(piece) = area(container)` is already marked trivial, so a proof of one earns nothing.
  Checked: no area-tight, proved, non-trivial case is unclaimed.
* A `lower_bound` contribution needs a bound *above* the one the record carries. The recorded bounds
  (Graham, Schaer/Meir, Peikert, MinMax Arena …) are already far above the area bound, so a new
  bound has to come from a real argument, not from counting.
* `proved` may be `null`: those are the conjectured records (~11.9k cases). A proof of the record
  value on one of them is a new theorem, not a formalisation. `cirindom/3`, `/4` and `/6` are such
  cases, and a one-row argument closes them (see below).

The live data, not the pinned snapshot, decides what is open: clone
`Darkstorme697/PackingArena-Verify` and read `data/records/<family>/<n>.json`. On 2026-12-26 it has
23 829 cases, none with `credits.first_lean_proof`, 659 with `proved`, and the open exact values of
the `circle` piece in a `circle`, `square` or `domino` are `cirincir/2`, `/3`, `cirinsqu/3`,
`cirindom/7`, `cirindom/15` … `cirindom/28`, `cirinsqu/34`, `/35`, `/36`, `/42`, `/137`, `/143`,
`cirinsqu/56`, `cirindom/18`, `/21`, `/84`.

**The active needle is `cirinsqu/3`.** The argument is written out in
`threads/packing-arena/cirinsqu-3-optimal/notes.md` (corner step, corridor step, two-sine step) and
checked numerically; what is missing is the Lean file. `cirincir/2`, `/3` and `cirindom/1` came from
this round and are deposited.

## The sum of squares identity (proved and deposited)

For three centres `a, b, d` the identity

    |a-b|^2 + |b-d|^2 + |d-a|^2 = 3(|a|^2 + |b|^2 + |d|^2) - |a+b+d|^2

with the three constraints `|a-b|, |b-d|, |d-a| >= 2` and `|a|, |b|, |d| <= R - 1` gives
`(R-1)^2 >= 4/3`. It proves `cirincir/3` (`1 + 2/sqrt(3)`, submission 12942), it is the same
argument as the `cirincir/3` lower bound already on file (4516), and together with the triangle
inequality for two centres it proves `cirincir/2` (`2`, submission 12943). Both are now optimality
proofs, not only lower bounds. `cirindom/1` (`2`, submission 12944) is the same one-circle
containment step in a box.

`space/proofs/cirincir-3.md` on the site records the `k`-centre version:
`R >= 1 + 1/(2 sin(pi/k))`. For four centres that is `1 + 1/sqrt(2)`, short of the true
`1 + sqrt(2)`, so a fourth circle in a circle needs an argument about the angles. The case is
answered on the record by a carried proof and stays out of reach of this identity.

## The corner and the corridor (three pieces in a box)

`cirinsqu/3` (`2 + 1/sqrt 2 + sqrt 6/2`, submission 17562) needed a different shape of argument, and
both halves are reusable for any three pieces in a box.

* **A corner.** Three points have a minimal axis-aligned bounding box whose four sides are touched,
  so by pigeonhole one point touches two sides, and the two are adjacent. In Lean: get the four
  extremes with `Finset.exists_min_image`/`Finset.exists_max_image` on `Finset.univ`, take the four
  witnesses in `Fin 3`, and prove that two coincide with
  `fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;> simp_all`. Each collision is
  either a corner or a box of zero width or height.
* **The corridor.** Two points in `[0, M]^2`, each at distance at least two from the corner and two
  apart from each other, force `M >= (sqrt 2 + sqrt 6)/2`. Each coordinate of such a point is at
  least `sqrt(4 - M^2)`, so the two points are within `sqrt 2 (M - s)` of each other with
  `s = sqrt(4 - M^2)`: `M - s >= sqrt 2`. Squaring gives `M s <= 1`, hence `M^2 (4 - M^2) <= 1`,
  and `M^2 >= 2` picks the root `2 + sqrt 3`. Degenerate (zero width) boxes are free: three points
  on a line have their pairwise squares each `<= w^2` and summing to at least `12`, so `w >= 2`.

Lean edges that cost time here: `set s := Real.sqrt ...` before `nlinarith`, or the `sqrt` atoms
blow the simplex past the heartbeat limit; make a lemma's numeric binders explicit
(`lemma corridor (M b1 b2 c1 c2 : ℝ)`) or a positional call is read as hypotheses; `fin_cases` under
`<;> first | ...` picks the wrong branch, while explicit `·` bullets per branch do not.

## Runbook: how to actually fill a session

The binding constraint on a long run is context, not wall clock. Every call costs a round trip plus
its output, so the way to get an hour of real work is to spend context on proofs and none on
orientation.

The loop:

1. write 80-150 lines into `/workspace/build/<case>.lean` (head + helpers + the new chunk), in one call;
2. `cd /workspace/checker/lean && lake env lean /workspace/build/<case>.lean 2>&1 | grep -E "error" -A 6 | head -30`;
3. patch only the failing tactic, never re-read the file, never print whole compiler output;
4. repeat until clean, then copy into the thread and commit.

Rules that keep it moving:

* state lives on disk (`/workspace/build`, the thread's `notes.md`, `strategy.md`, `tasks/`), never in
  the transcript;
* the task store is `tasks/` (`@creadev.org/tasks`, CLI at
  `/workspace/tooling/node_modules/.bin/creadev-tasks`): `check tasks` before every commit, and a
  line in `tasks/log/<date>.md` for anything the status column cannot say;
* repetitive branches — five sectors, `k` sides, ten vertex pairs — are *generated* by a Python
  script that prints Lean, so one compile checks all of them instead of twenty hand-written cases;
* prefer extending a compiling file over rewriting it; keep the last green version as the base.

Stop conditions, in order: (1) `#print axioms <theorem>` gives exactly
`[propext, Classical.choice, Quot.sound]`; (2) a named lemma is proved, pushed, and lint is clean;
(3) a blocker is reduced to a smaller *stated* blocker recorded in `notes.md`. "It compiles" is not a
stop condition, and neither is a clean commit.

## The `.this` container (the brain's home)

`.this/` at the repo root is a conformant `.this` v3.0.0 tree: `this.json` declares `tombstone` (required)
and `brain`; `.this/private/keystone` is a **symlink** to `brain/packing-arena/`, which the spec
endorses ("adoption costs a link"). `node <dotthis>/scripts/doctor.cjs .this` must print
`DOCTOR: PASS (0 refusals)`. The keystone keeps the spec's four names — `identity.md`, `scope.md`,
`guidance.md`, `chain.md` — next to vant's `goals.md`, `lessons.md`, `errors.md`, so both readers work.
Keep the two name families in sync: `scope` is the milestone (what `goals.md` holds), `guidance` is the
rules of engagement (what `lessons.md` + `errors.md` hold), `chain` is the lineage.

## The vant brain (crew, memory)

Brain source of truth: `brain/packing-arena/{identity,goals,lessons,errors}.md` in this repo. Vant
lives at `/workspace/vant` (source checkout, `node bin/vant.js <cmd>`), org `creadev`, dept
`packing-arena`, team `circles`, agents `pentagon-scribe`, `octagon-scribe`, `certifier`.

**Cloud lanes**: five reusable OpenHands Cloud agent profiles `theorums-packing-1..5`; a shift is a
conversation started with `agent_profile_id` (never a new profile per task). Recipe, ids, and the
standing briefs are in `brain/packing-arena/crew.md`. Vant's own agents are the local org; the cloud
lanes are where work actually runs, each with its own sandbox.

**Vant refuses symlinks** in the brain (`SECURITY_SYMLINK_ATTACK`), so the brain files are copied into
`models/private/vant/` and `models/public/packing-arena/`; copy back what was learned before you stop,
and treat `vant sync --push` as the offsite lineage once `GITHUB_REPO` is set. `vant load` should say
`Files: config, errors, goals, identity, lessons`.

Read the four brain files at the start of a session and write them back at the end: that is what
survives a context blowout.

## The two-piece machine

`threads/packing-arena/library/sweep.lean` proves, for **any** set `S ⊆ ℝ²`,

`Nonempty (Packing 2 (Circle 1) S) ↔ ∃ x y, x ∈ erode S ∧ y ∈ erode S ∧ 2 ≤ dist x y`

where `erode S = {x | ∀ p, dist p x < 1 → p ∈ S}`. No convexity is used, so it applies to the cross,
the L-tromino and the T-tetromino as well as to the polygons. Every `cirin*/2` case is then a
diameter computation on the erosion, and the packing bookkeeping (disjointness, containment, the
arbitrary-isometry-to-translation conversion) is done once and for all.

Lean notes from building it, all cheap now and expensive later:

* from a packing, the centres arrive as `(P.embeddings i) 0` under an *arbitrary* isometry, so
  `isometry_image_circle_one` (an isometry sends `Circle 1` to the open unit disk about its image of
  the origin) is what bridges to `addRight`; `rw [image_circle_one] at hq` then `rw
  [isometry_image_circle_one]` is the working order;
* `P.disjoint (by decide : (0 : Fin 2) ≠ 1)` has to be given an explicit type, otherwise it stays a
  beta-redex and no rewrite fires;
* `Disjoint` on sets is best opened with `rw [Set.disjoint_left]`, not with
  `Set.disjoint_iff_inter_eq_empty` plus `Set.eq_empty_iff_forall_not_mem` (the latter is not the
  current name);
* `Circle 1` membership simplifies with `simpa only [Circle, Set.mem_ofPred_eq, NNReal.coe_one,
  one_pow]`, because the radius is a `ℝ≥0` and appears squared;
* to compare squares of distances, `rw [div_pow, dist_sq_eq, dist_sq_eq]` rewrites the *inner*
  distance too; `rw [dist_sq_eq]` twice does not, since the second occurrence is not squared;
* build the two centres with `Fin.cases x (fun _ => y)` rather than an `if`, so that `Fin.cases_zero`
  and `Fin.cases_succ` discharge the reductions instead of `if_pos`/`if_neg` case splits.

## Regular polygons: erosion and the six normals

`cirinhex/2` (`1 + 2/sqrt 3`, submission 17594) is the model for any case whose container is a
regular polygon: the six half-planes of `RegularPolygon 6 s` have normals `n_i = (cos i pi/3,
sin i pi/3)` at `s sqrt(3)/2`, so a centre is one inside every side, which erodes the hexagon to a
similar hexagon of side `s - 2/sqrt(3)`, and the diameter of that hexagon is what the two centres
must fit into.

Lean notes, all of them expensive to rediscover:

* **`set` the centres first.** `hex_six (P.inside 0)` states inequalities about `a 0` where the
  packing gives `((P.embeddings 0) 0).ofLp 0`; `linarith` treats them as different atoms. Do
  `set a : ℝ² := P.embeddings 0 0` and then `rw [dist_sq_eq, ← ha, ← hb]` on the separation.
* **Never `fin_cases` a `Fin` index that has to match a trig lemma.** `fin_cases` leaves
  `↑↑⟨1, ⋯⟩` while a lemma stated as `Real.cos (2 * Real.pi * ((1 : Fin 6) : ℝ) / 6)` has `↑↑1`, and
  the rewrite silently does not fire. Instead prove the disjunction `i = 0 ∨ … ∨ i = 5` by
  `fin_cases i <;> simp` and `rw [h1, hexc1, hexs1]`, which substitutes the literal the lemma uses.
* **Twelve trig values** at `2 pi i / 6`: `have harg : 2 * Real.pi * ((k : Fin 6) : ℝ) / 6 = <nice>`
  by `norm_num` (kills the `Fin` coercion) then `ring_nf` (the identity in `pi`), then
  `Real.cos_pi_div_three`, `Real.cos_pi_sub`, `Real.cos_neg`, `Real.two_pi_sub`, `Real.cos_pi`.
  `push_cast` does not remove `↑↑k`; `norm_num; ring_nf` does.
* **Dividing by an irrational**: `nlinarith` cannot go from `sqrt 3 / 2 <= s * sqrt 3 / 2 - 1` to
  `1 + 2/sqrt 3 <= s`. Rewrite the goal to `(sqrt 3 + 2) / sqrt 3 <= s` with `field_simp` and then
  `rw [div_le_iff₀ r3pos]`.
* **A `fun` in a structure literal swallows the next field.** `embeddings := fun i => …` followed by
  `disjoint := …` parses as one term; parenthesise every `fun`, or use `refine ⟨⟨f, ?_, ?_⟩⟩`.

## The pentagon, and the support function without sectors

`cirinpen/2` (`sqrt 5 + 2 sqrt(5 - 2 sqrt 5) - 1`, submission-free, judge accepted 2026-12-27):
`threads/packing-arena/cirinpen-2-optimal/Proof.lean`. The eroded pentagon has inradius `rho` and
circumradius `rho / cos(pi/5)`; the diameter bound is `|x - y| <= 2 sin(2 pi/5) rho / cos(pi/5)`.
What made it the cheapest odd polygon so far is that no sector is ever chosen:

* `NA`: `N (j+2) = 2 cos(2 pi/5) N (j+1) - N j`, `NB`: `N (j-1) = 2 cos(2 pi/5) N j - N (j+1)`,
  `NV`: `N j + N (j+1) = 2 cos(pi/5) V j`; five radical checks each, then no more trigonometry.
* maximum of `u . V j` over the five vertices, at `j`. With `X = u . N j`, `Y = u . N (j+1)` and
  `c = cos(2 pi/5)` this gives `0 <= X - c Y` and `0 <= Y - c X`, which *are* the cone conditions:
  `a = (X - cY)/(1-c^2)`, `b = (Y - cX)/(1-c^2)` are nonnegative and `u = a N j + b N (j+1)`
  follows from `u . N j = a + cb`, `u . N (j+1) = b + ca` and `N j × N (j+1) = sin(2 pi/5) != 0`.
* `rho >= 0` is a real step: sum the five constraints, `sum_i N i = 0`, so `5 rho >= 0`.
* State the width bound division-free (`cos(pi/5) * (u . x) <= rho * (u . V j)`) so the diameter
  step stays `linarith`.

Lean edges, all new and all reusable:

* `field_simp` normalises `2 * √5` to `√5 * 2`; a squared-root lemma used after it must be stated in
  that shape (`sqCv`, `sqAv`, `acv`). `nlinarith` never multiplies a hypothesis by a variable, so it
  cannot turn `C^2 = 10 + 2√5` into `(√5-1) C^2 = 8√5`: `field_simp`, `rw [sqCv]`, then `nlinarith`.
* `fin_cases i` leaves `⟨0, ⋯⟩`, and `Nvec_zero : Nvec 0 = …` will not match it; `show` the statement
  with the literal index first. `(4 : Fin 5) + 1 = 0` is `rfl` but `(j+1)+1 = j+2` is not: prove
  `fin_add_two`, `fin_sub_add_one` by `fin_cases j <;> rfl`.
* `RegularPolygon`'s side condition is `q 0 * cos …` while `dot (Nvec i) q` is `cos … * q 0`, so they
  are not definitionally equal. One `ring` lemma stated with `/ ((5 : ℕ) : ℝ)` (the shape
  `RegularPolygon` writes) bridges them; without it `show` fails with "not definitionally equal".
* Cauchy–Schwarz in the plane: `dot u v = inner ℝ u v` (via `PiLp.inner_apply`, `mul_comm`), then
  `abs_real_inner_le_norm`. From `‖d‖^2 <= m^2` use `sq_le_sq` and `abs_of_nonneg`, not `nlinarith`.
* `linear_combination -hXX` where `linarith` fails on a commuted monomial (`a + c*b = X` against
  `X - (a + b*c) = 0`).
* `simp only […, pt]` leaves `(single 0 1 + single 1 0).ofLp 0` unreduced: use `pt_zero`, `pt_one`.
  `rw [show q = c + (q - c)]` also rewrites inside `q - c`; use `conv_lhs`.
* A `noncomputable section` must be closed by a bare `end` before `end SquarePacking`.

To rebuild the checking environment without building Mathlib: elan with `--default-toolchain none`,
clone PackingArena-Verify at the pin, `lake exe cache get` (7.7 GB of oleans, ten minutes), then
`judge_lean.py … --mathlib <that lean/ directory>`.

## The domino row bound (proved and deposited)

For `n` unit circles in a `Domino side` the centres lie in `[1, 2s−1] × [1, s−1]`, and any two are
at least two apart. Write `H = s − 2`. If `H ≤ 2`, any two centres differ by at least
`√(4 − H²)` in x, so `(n−1)√(4−H²) ≤ 2H + 2`. Solving gives the record exactly:

| case | bound from the quadratic | deposit |
|---|---|---|
| `cirindom/3` | `H = (√7−1)/2`, so `s = 3/2 + √7/2` | 12804 |
| `cirindom/4` | `H = (12√3−4)/13`, so `s = (22+12√3)/13` | 12929 |
| `cirindom/6` | `H = (20√7−4)/29`, so `s = (54+20√7)/29` | 12930 |

All three are the recorded values, so the packing is optimal. The arrangements are one row with
centres alternating between `y = 1` and `y = 1 + H`, spaced `g = (2H+2)/(n−1)` in x; then
`g² + H² = 4` holds exactly, and the last centre sits on `x = 2s−1` and `y = s−1`.

Reusable pieces, all in `threads/packing-arena/cirindom-*/Proof.lean` (`n`-generic, no `sorry`):

* `finset_span`: `n` reals pairwise `g` apart inside `[A, B]` leave `(n−1)g` of room. Induction on
  the minimum of the finset (`Finset.exists_min_image`, then `Finset.strongInductionOn`).
* `cirindom_row_bound`: the inequality above, for any `n` and any `side`.
* `cirindom_arrangement`: the one-row packing for any `n ≥ 1` given `H, g` with `g² + H² = 4` and
  `(n−1)g = 2H + 2`. Distance case split on `j − i = 1` versus `j − i ≥ 2`, not on parity.

Two traps when reusing this: state the theorem with the challenge's own expression
(`22 / 13 + 12 * √3 / 13`, not `(22 + 12 * √3) / 13`), and in the far branch the naturals to reals
step needs `omega` on `ℕ` first (`i + 2 ≤ j`), never `linarith` on cast differences. `n = 5` has a
decimal record value, so its lower bound is exact but the arrangement is truncated; leave it alone.

Certificates land as the artifact body itself (a sigstore bundle JSON, not a zip):
`curl -sL -H "Authorization: Bearer $GITHUB_TOKEN" .../actions/artifacts/<id>/zip`.

## The submission path: the gate before the deposit

`projects/packing_arena/deposit.py` is the gate; `agent_submit.py` runs it and sends only what it
accepts. `python3 -m tools.theorums submit <thread>` is the gate as a dry run (exit 1 on a
refusal, one `REFUSED  …` line per reason), `--send` is the same gate and then the arena. The
transcript of a run over every thread is `labs/t002-submit-dry-run.md`.

`python3 -m tools.deposit <thread>…` is the same gate as a batch, and it is where the
trivial-or-fills rule lives (`record_refusals`, imported by the gate): it reads each thread's live
record, prints the verdict, and prints or `--write`s the payload the rest of the gate produces.
`--judged` adds every thread with a judge receipt, `--record FILE` reads a fixture instead of the
live record (that is how the ready path is tested: all seven judged `cirin*/1`-`cirin*/2` threads
are `best.trivial`, so none of them produces one). Its transcript is
`labs/t013-deposit-dry-run.md`. A refusal the record dictates is kept even when a later step
(payload, certificate) also fails: `cirinoct/2` lost its `best.trivial` line that way before.

What it refuses, in the words of the record: `best.fills` (the areas prove the value; the arena
refuses it too), `best.trivial` (nobody is credited for an obvious construction — **this
repository's rule, not the arena's**: the site's own `merge_contribution` would publish an
optimality proof into a trivial record, and 5 of the 8 records with a `best.proved.lean` are
trivial), a Lean proof already on file (compare `proof.sha256` to say "this very proof"), a
thread not `verified` or already sent, and a certificate that is not about `Proof.lean` as it
stands. `cirinhex/2` and `cirinpen/2` are both `trivial`, so both are refused, which is why the
pentagon was left submission-free.

Two checkouts, two purposes. The judge is pinned (`vendor/packing-arena-verify`, commit in
`verify.pins`); the deposit rules are not — `fetch_checker.py --live` puts `main` in
`vendor/packing-arena-main` (sparse: `packing_verify`, `tools`, `data/families.json`,
`lean/Definitions.lean`), and the gate prefers it. The record is always read live from
`data/records/<family>/<n>.json` at `main`; `PACKING_ARENA_DATA` is the offline override. A
pinned data snapshot is older than some records, so never deposit from one.

The arena's own decision function is importable and cheap:
`importlib.util.spec_from_file_location` on `<checkout>/tools/add_deposit.py`, then
`merge_contribution(record, {"id": 0, "created_at": …, "display_name": …, "confirmed_names": [],
"payload": payload})` → `(new_record, what)` or a `Refused` with the site's wording. It wants
`record["credits"]` with all three slots present (set the missing ones to `None`) and `best` for an
optimality proof. This is what makes a lower bound that beats nothing by 1e-6, or a proof that
follows from another case, fail before it is sent.

The payload is rebuilt from the certificate, never from the manifest's memory of it: case, kind
and value are the certified ones, and the result must equal the committed `contribution.json`.
The certificate is checked against the live challenge by `certificates.statement_hash`; a
difference means the case was restated and the proof must be certified again. `Proof.lean` is
hashed as it stands — edit a proof after certifying and the gate says so. `statement.lean` is a
note, not a refusal (the certificate pins the statement by hash).

Judge receipts have three shapes in this repo — `{"result": {…}}` (the `judge.py` adapter),
`{"verdict": {…}}` (some older runs), `{"Proof.lean": {…}}` — and a thread with no receipt falls
back to the `verdict` string inside the certificate. `axioms` in a receipt must be inside
`propext, Classical.choice, Quot.sound`. `sigstore` is optional (`pip install sigstore`); when it
is there the gate verifies the bundle as the site does, GitHub owner lookup included.

`--send` writes the receipt and sets `submit.status = "sent"`, adding `submit.receipt` if the
manifest lacks it (lint needs it once sent). The deposit action runs the gate as a dry run
*before* it commits the certificate, so a refused deposit leaves nothing behind.
