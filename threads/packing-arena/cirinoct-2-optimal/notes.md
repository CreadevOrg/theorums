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
