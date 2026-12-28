# Two unit circles in a regular octagon need side (sqrt 2 - 1)(2 + sqrt(2 + sqrt 2))

Status: proved. `Proof.lean` has no `sorry`, compiles against the pinned Mathlib, and
`#print axioms SquarePacking.cirinoct_2_optimal` gives
`[propext, Classical.choice, Quot.sound]`.

## The value

    (√2 - 1) * (2 + √(2 + √2)) = 2 tan(π/8) (1 + cos(π/8)) = 1.593793989476373...

The live record (`data/records/cirinoct/2.json`) carries `1.593793989477`, `trivial: true`,
`credits.first_lean_proof: null`, and an arrangement at
`±(0.92387953251131, 0.3826834323651)`, which is `±(cos π/8, sin π/8)`. The record's decimal is
"close to" the optimum, not exact, so the statement needs an exact value: the challenge generator
refuses `1.593793989477` for `optimal` and accepts `--value "(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))"`.
Checked independently in Python before writing Lean: the value reproduces the record's digits, and
the two-centre arrangement below is exactly 2 apart at it.

## The lower bound

`RegularPolygon 8 s` is the intersection of the eight half-planes with outward normals
`n_i = (cos(iπ/4), sin(iπ/4))` at distance `b = s / (2 tan(π/8)) = s(√2+1)/2` from the centre.
A centre `c` of a packed unit disk is at least `1` inside every side (the point `c + t n_i` is in
the disk for every `t < 1`), so `n_i . c + 1 <= b`. The normals come in opposite pairs
(`n_{i+4} = -n_i`), so in terms of `ρ = b - 1`,

    |n_i . c| <= ρ   for i : Fin 8.

Four of the eight suffice, the normals at 0, π/4, π/2, 3π/4:

    |c_x| <= ρ,  |(c_x + c_y)·(√2/2)| <= ρ,  |c_y| <= ρ,  |(c_y - c_x)·(√2/2)| <= ρ.

For the two centres, every one of these differences is at most `2ρ` (`|p - q| <= |p| + |q|`). Write
`d = a - b`, `M = 2ρ`. Then `|d_x| <= M`, `|d_y| <= M`, `|(d_x + d_y)·(√2/2)| <= M`,
`|(d_y - d_x)·(√2/2)| <= M`, and the last two say `|d_x + d_y| <= √2 M`, `|d_y - d_x| <= √2 M`.

The width lemma (`oct_bound`, `oct_two`): those four bounds give

    d_x^2 + d_y^2 <= (4 - 2√2) M^2.

The proof is a case analysis in `a = |d_x|`, `b = |d_y|`: `a + b <= √2 M` (`oct_diag`: the larger
of `|d_x + d_y|`, `|d_y - d_x|` is `a + b`), `a <= M`, `b <= M`. If `b <= (√2 - 1)M` then
`a^2 + b^2 <= M^2 + (√2-1)^2 M^2 = (4 - 2√2) M^2`; otherwise `a <= √2 M - b` and
`a^2 + b^2 <= (√2 M - b)^2 + b^2 = 2M^2 - 2√2 M b + 2b^2`, which is at most `(4 - 2√2)M^2` because
`(b - (√2-1)M)(b - M) <= 0`. The constant is sharp at `(a, b) = (M, (√2-1)M)`, i.e. along a normal.

The centres are `2` apart, so `4 <= d_x^2 + d_y^2 <= (4 - 2√2)(2ρ)^2`, hence
`ρ^2 >= 1/(4 - 2√2) = (2 + √2)/4`, hence `ρ >= √(2 + √2)/2 = cos(π/8)`. Finally
`b = ρ + 1` and `s = 2b/(√2 + 1) = 2(√2 - 1)b`, so

    s >= 2(√2 - 1)(1 + cos(π/8)) = (√2 - 1)(2 + √(2 + √2)).

## The arrangement

At `s = (√2 - 1)(2 + √(2 + √2))` the inradius is `b = 1 + √(2+√2)/2`, so `ρ = √(2+√2)/2`. Put the
two centres at the two opposite vertices of the eroded octagon on the diagonal through `n_1`:

    ±(ρ, (√2 - 1)ρ).

Each touches sides `0` and `1` exactly (`c_x = ρ` and `(c_x + c_y)/√2 = ρ`), and the other two forms
are `(√2-1)ρ <= ρ`. The distance between them is

    2ρ √(1 + (√2-1)^2) = 2 · √(2+√2)/2 · √(4 - 2√2) = √((2+√2)(4-2√2)) = √4 = 2.

## Checked numerically

At the value: centres `±(0.9238795325, 0.3826834324)`, distance exactly `2`; `b = 1.9238795325`; and
`2 tan(π/8)(1 + cos π/8) = 1.5937939895` against the record's `1.593793989477`. The width constant
`max (d_x^2 + d_y^2)/M^2` over the four strips, by grid search, is `1.171396` against
`4 - 2√2 = 1.1715729`, at the vertex `(-1, -(√2-1))`.

## In Lean

`Proof.lean` is the challenge's own preamble (imports plus `Mathlib.Tactic` and
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan`, which carries `Real.tan_two_mul`), the
three definitions verbatim, then:

* `oct_diag`, `oct_two`, `oct_bound` — the width lemmas, with `√2` an opaque atom and `r2sq`;
* `tan_pi_div_eight` — `tan(π/8) = √2 - 1` from `Real.tan_two_mul` and `tan(π/4) = 1`; Mathlib has
  no `tan_pi_div_eight` (only `tan_pi_div_six`, `tan_pi_div_four`, `tan_pi_div_three`), so the
  double-angle route is required;
* `octc0..octc7`, `octs0..octs7` — the eight cosine and sine values at `iπ/4`, from
  `cos_pi_div_four`, `cos_pi_div_two`, `cos_pi`, `cos_pi_sub`, `cos_add_pi`, `cos_two_pi_sub`;
* `oct_erode`, `oct_forms` — the eight half-plane inequalities collapsed to the four forms;
* `cirinoct_2_lower`, `disk_in_oct`, `oct2`, `oct2_sep`, `oct2_in` — the two halves;
* `cirinoct_2_optimal` — `IsLeast` of the value.

Traps that cost time: `Real.tan_pi_div_eight` does not exist; `rw [oct_support]` does not fire on the
`Real.pi / ↑8` that `RegularPolygon` writes, so the support lemma is re-stated with the `(8 : ℕ)` cast
and `simpa`; `nlinarith` cannot get `0 < √2` from `√2^2 = 2` alone (the negative root), so `r2pos`
comes from `Real.sqrt_pos`; `field_simp` on `s / (2(√2-1)) = s(√2+1)/2` splits on the sign of `s`,
and `div_eq_iff` plus a `calc` with `(√2-1)(√2+1) = 1` does instead.

## Judge

See `receipts/judge.json` for the verdict of the pinned `tools/judge_lean.py`, and the log entry for
the run date, branch and commit.

## Report

- Theorem closed: `SquarePacking.cirinoct_2_optimal`, `IsLeast` of `(√2-1)(2+√(2+√2))`.
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.
- Judge (`tools/judge_lean.py`, pinned checker, `--no-sandbox`, `--mathlib` the built checker):
  `accepted: true`, "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda".
  Verdict in `receipts/judge.json`.
- Branch `staging`; the proof is in commit `7516633fa432b421851ffce7aacb38a1893d4c1f`.
- Pushed tree verified from a clean clone at `bd20574`: `Proof.lean` md5
  `d5e132310a3d8238471e6da00fd37a9e`, and the judge accepted that clone's copy as well.


## Independent re-verification (2026-12-27, rebuilt container)

The container was rebuilt, so the proof was re-checked from scratch rather than trusting the earlier
receipt. `elan 4.5.0` (`--default-toolchain none`), a clone of `Darkstorme697/PackingArena-Verify` at
the pin `b7dd06b055525e47f21297b41372210d041c6c44`, and `lake exe cache get` (7.7 GB of oleans)
reproduce the checker; `lean-toolchain` is `leanprover/lean4:v4.37.1`.

- **The constant, recomputed first.** `(√2-1)(2+√(2+√2)) = 1.59379398947637`. The live record
  `data/records/cirinoct/2.json` carries `best.value = 1.593793989477` (`trivial: true`,
  `credits.first_lean_proof: null`), so `--value` is exact and matches the record. The task brief's
  stated `1 + √2 = 2.4142…` is geometrically wrong: at side `1 + √2` the eroded octagon has apothem
  `1.914` and diameter `2·1.914/cos(π/8) = 4.14`, far more than `2`, so two unit disks fit at a
  much smaller side. At `s = (√2-1)(2+√(2+√2))` the diameter is exactly `2`. The hint was not used;
  the geometry and the live record fix the value.
- **Compiles, no `sorry`.** `lake env lean` on this `Proof.lean` under the pin: exit 0,
  `grep -c sorry` = 0, one `^theorem cirinoct_2_optimal`.
- **Axioms.** `#print axioms SquarePacking.cirinoct_2_optimal` →
  `'SquarePacking.cirinoct_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **Judge, re-run.** `python3 tools/judge_lean.py cirinoct 2 optimal Proof.lean
  --value "(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))" --no-sandbox --mathlib <checker>/lean` returned
  `{"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron,
  lean4lean, nanoda", "details": ""}` — identical to `receipts/judge.json`.
- **Checks.** `python3 -m tools.theorums lint` → 60 threads, 0 invalid; `creadev-tasks check tasks`
  → PASS (15 tasks, 6 open, 0 problems).
- **Branch / commit.** `staging`. `Proof.lean` is present at
  `deb682b6dd87a8a084d649b0552fd9dc43858807` (origin/staging tip when re-verified); this note is the
  child commit. `Proof.lean` md5 `d5e132310a3d8238471e6da00fd37a9e`.

## T013: the deposit path, dry run (2026-12-27)

No proof changed; this is the deposit verdict for the thread, recorded where the proof lives.

* **Record.** `cirinoct/2` is `best.trivial: true` with no `fills`, so
  `python3 -m tools.deposit cirinoct-2-optimal` refuses it on `best.trivial`.
* **Two more refusals, both true.** The thread proves `(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))`, and the
  record's value is the twelve-digit `1.593793989477`; `records.compare_values` puts the exact value
  `6.3e-13` *below* it, so an optimality payload would have to carry the record's text, not the exact
  form. And there is no certificate yet: `receipts/` holds only `judge.json`, so no certify run has
  happened for this thread.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*. It uses the `{"Proof.lean": …}` shape and **names no axioms**, so the
  gate can only note that; the axiom list above is the one recorded in `tasks/log/2026-12-27.md`
  (T007) and was not re-run in this session, which had neither toolchain nor Mathlib.
* **Not sent.** `submit.status` stays `not-submitted`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5
  `d5e132310a3d8238471e6da00fd37a9e`), the theorem exactly once, `grep -c sorry` = 0.


## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinoct_2_optimal
    -- 'SquarePacking.cirinoct_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinoct 2 optimal Proof.lean --value '(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `d5e132310a3d8238471e6da00fd37a9e`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `abf273c763dd37df79313e3efb60afd1c2a9fecf528000500f4ed8318b3f9993`):

    #print axioms SquarePacking.cirinoct_2_optimal
    -- 'SquarePacking.cirinoct_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinoct 2 optimal Proof.lean --value='(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))' --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
