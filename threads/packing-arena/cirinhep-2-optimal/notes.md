# cirinhep/2 — two unit circles in a regular heptagon

## The question

What is the least side `s` of a regular heptagon that holds two unit circles? The record says

    best.value = -2-4*cos(pi/7)+8*cos(pi/7)*cos(pi/7)+8*sin(pi/7)
                 +8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)
               = 1.85323297344031

## The claim

That value is the exact optimum, and it is nothing heptagon-specific: it is the value the *generic*
two-centre argument gives for every odd polygon whose longest diagonal binds,

    s = 2 tan(pi/7) * (1 + cos(pi/7) / sin(3 pi/7)).

Measured against the record's own string:

| quantity | value |
|---|---|
| record `best.value` | 1.8532329734403161 |
| `2 tan(pi/7) (1 + cos(pi/7)/sin(3 pi/7))` | 1.8532329734403148 |
| difference | 1.3e-15 |

So the heptagon is not like `cirinsqu/3` (where the square's corners forced a corridor argument):
here the two circles sit on the longest diagonal, each in a corner between two sides, and the
eroded heptagon's *diameter* is the binding constraint. The record's own placements say the same:

    {x: 1-2cos(pi/7), y: 6s/7 + 12 s cos/7 - 8 s cos^2/7}
    {x: -1-2cos(pi/7)+4cos^2(pi/7), y: 6s/7 - 16 s cos/7 - 8 s cos^2/7}      (s = sin(pi/7))

## What would refute it

* a packing with `s` smaller than the value (the record's certificate is one — it is the same
  arrangement to fifteen digits, so this is not in question);
* a proof that the two centres can be *closer* than the diagonal allows, which is excluded as soon
  as the width lemma below holds — the lemma is exactly the statement that the eroded heptagon's
  support function is at most `rho / cos(pi/7)`.

## Where the record stands

* `best.trivial` is `true`, `best.proved` is `null`, `best.fills` is `null`.
* `credits.lower_bound` is Graham 1968, `1.73553495647`, carried over from `cirincir/2` through
  `cirinhep/1`. Our value is `0.1177` above it.
* `trivial: true` means the case earns nothing. The reason to do it anyway: `k = 7` is the first odd
  polygon whose cosine has no nested-radical form, so this is the template for every odd `k`, and
  the record's value turning out to be the generic diagonal value means the pentagon's three steps
  carry over without a new idea — only with the constant pinned differently.

## The four steps (the pentagon's, with `k = 7`)

1. **Erode.** A centre of a packed unit disk is at least one from every side, so with
   `rho = s/(2 tan(pi/7)) - 1` the centres lie in `{x | n_i . x <= rho, i : Fin 7}`, where
   `n_i = (cos (2 pi i/7), sin (2 pi i/7))`.
2. **Width.** For a unit `u` and a point `x` of the eroded heptagon,
   `cos(pi/7) * (u . x) <= rho * max_j (u . V_j)`, where `V_j = n_j + n_{j+1}` is the vertex
   direction between sides `j` and `j+1`. This is the one hard lemma, `hep_width`.
3. **Diameter.** Apply the width lemma at `u` and at `-u` to the two centres; Cauchy–Schwarz over
   the ten vertex pairs gives `|V_p - V_q| <= 4 cos(pi/7) sin(3 pi/7)`, hence
   `2 cos(pi/7) <= 2 sin(3 pi/7) * rho`, i.e. `rho >= cos(pi/7)/sin(3 pi/7)`.
4. **Close.** `s = 2 tan(pi/7) (rho + 1) >= 2 tan(pi/7) (1 + cos(pi/7)/sin(3 pi/7))`, which is the
   record's value.

## Pinned: `cos (pi / 7)`

The pentagon was proved with `cos(pi/5) = (1 + sqrt 5)/4` and `sin(2 pi/5) = sqrt(10 + 2 sqrt 5)/4`,
so three identities of nested radicals were all the trigonometry there was. The heptagon has no such
form: `cos(pi/7)` generates a cubic field (`8 x^3 - 4 x^2 - 4 x + 1`, whose roots are
`cos(pi/7)`, `cos(3 pi/7)`, `cos(5 pi/7)`) and it has no expression in real radicals. So the constant
is pinned twice and nothing else is assumed:

* **a decimal box**, `0.89 < cos(pi/7) < 0.91`, from `Real.cos_bound` at `x = pi/7` (the order-2
  Taylor bound `|cos x - (1 - x^2/2)| <= x^4 * 5/96`) with `Real.pi_gt_d6` and `Real.pi_lt_d6`.
  The box is what makes the cubic *usable*: it selects `cos(pi/7)` from the three roots
  (`0.9010`, `0.2225`, `-0.6235`).
* **the cubic**, `8 c^3 - 4 c^2 - 4 c + 1 = 0`, from Chebyshev: `T 7 (cos (pi/7)) = cos pi = -1`,
  `T 7 x = 64x^7 - 112x^5 + 56x^3 - 7x`, and the ring identity
  `(x + 1)(8x^3 - 4x^2 - 4x + 1)^2 = T 7 x + 1`; the `x + 1` factor is not a root because `c > 0`.

Proved in `Proof.lean`: `cos7_box`, `T7eval`, `T7_factor`, `T7_at_cos7`, `cos7_cubic`,
`cos7_pos`, `cos7_lt_one`, `cos14_pos`, `cos14_lt_one`, `one_add_cos14`,
`one_sub_cos14_sq_pos`.

The two facts the support argument actually consumes are the last three: `0 < cos(2 pi/7) < 1`,
`1 - cos^2(2 pi/7) > 0`, and the half-angle `1 + cos(2 pi/7) = 2 cos^2(pi/7)` (which is
`Real.cos_two_mul` and nothing more). Everything else downstream is `nlinarith` on the cubic.

## The one hard lemma (stated, open)

```lean
theorem hep_width {rho : ℝ} {u x : ℝ²} (hu : dot u u = 1)
    (hx : ∀ i : Fin 7, dot (Nvec i) x ≤ rho) :
    ∃ j : Fin 7, (∀ i : Fin 7, dot u (Vvec i) ≤ dot u (Vvec j)) ∧
      Real.cos (Real.pi / 7) * dot u x ≤ rho * dot u (Vvec j) := by
  sorry
```

It is the `k = 7` case of `pent_width`, and it has the same three parts:

1. a maximum of `u . V` at `j` (from `Finset.exists_max_image`), which by the recursion
   `Nvec (j+2) = 2 cos(2 pi/7) • Nvec (j+1) - Nvec j` gives `0 <= X - c Y` and `0 <= Y - c X` for
   `X = u . Nvec j`, `Y = u . Nvec (j+1)`, `c = cos(2 pi/7)`;
2. the cone decomposition `u = a • Nvec j + b • Nvec (j+1)` with `a, b >= 0` (from the two
   inequalities and `1 - c^2 > 0`), the only place the pinned cubic enters: `a` and `b` are
   `(X - cY)/(1-c^2)` and `(Y - cX)/(1-c^2)`;
3. multiply the two constraints at `j`, `j+1` by `a`, `b` and add, then read the sum as
   `cos(pi/7) * u . x <= rho * u . V_j` through the half-angle pin.

What is *not* constant-generic is only the recursion of part 1: seven applications of the
product-to-sum identity (`Real.cos_add_cos`, `Real.sin_add_sin`), one per index. Parts 2 and 3 are
the pentagon's `nlinarith` block with `cos(2 pi/7)` in place of `(sqrt 5 - 1)/4`, which is why the
lemma is worth stating in this exact shape rather than re-deriving a bespoke heptagon version.

## The closing algebra is exactly the cubic

Clearing denominators by `c * sin(3 pi/7)` and reducing with `s^2 = 1 - c^2` (`s = sin(pi/7)`,
`sin(3 pi/7) = 3s - 4s^3`, `tan(pi/7) = s/c`), the difference of the two sides of step 4 is

    c * sin(3 pi/7) * [ 2 tan(pi/7)(1 + cos(pi/7)/sin(3 pi/7)) - (record expression) ]
      == -2 * (8c^3 - 4c^2 - 4c + 1) * (4c^4 + 2c^2 s - 5c^2 + 1)      (mod s^2 = 1 - c^2)

so the closing step is a polynomial identity modulo the pinned cubic and nothing else — no identity
special to seven, just the pin doing its work. (Checked symbolically, and numerically to 1.3e-15.)

## What is left, in order

1. `hep_width` — the stated lemma above. The recursion for the seven normals is mechanical; the
   `a, b >= 0` step is the pentagon's.
2. `hep_diameter` (`2 cos(pi/7) <= 2 sin(3 pi/7) rho`): needs `sum_i N_i = 0` for `rho >= 0`
   (telescoping with `Real.cos_add_cos`, as `Nvec_sum` in the pentagon) and
   `|V_p - V_q| <= 4 cos(pi/7) sin(3 pi/7)` over the 49 pairs, which the cubic evaluates.
3. The arrangement: the record's two placements fit at `s = value`, i.e. seven one-sided
   inequalities each, at coordinates of the form `a + b cos + c cos^2`.
4. The closing identity in Lean, from the pin (see above).

## Status

`draft`. No receipt, `verify.proofs = []`, `kind = theorem` until `hep_width` lands. `Proof.lean` is
the challenge file (its own header, `Circle`, `RegularPolygon`, `Packing`, and the challenge's
statement of `cirinhep_2_optimal` with the challenge's `sorry`) plus the pinned constants and the
stated lemma; it carries exactly one `sorry` of our own, in `hep_width`. Nothing here has been sent
to the arena, and this case is `trivial: true` anyway.

## The constant pinned numerically first (2026-12-27)

Before any Lean, with `mpmath` at 50 digits:

| quantity | value |
|---|---|
| record `best.value` `-2-4c+8c²+8s+8sc-16sc²` | `1.8532329734403149058199349641` |
| `2 tan(pi/7) (1 + cos(pi/7)/sin(3 pi/7))` | `1.8532329734403149058199349641` |
| difference | `-5.3e-51` |
| `8c³ - 4c² - 4c + 1` at `c = cos(pi/7)` | `5.3e-51` |
| `cos(pi/7)`, `sin(pi/7)`, `cos(2 pi/7)` | `0.9009688679…`, `0.4338837391…`, `0.6234898018…` |

So the record's closed form *is* the generic diagonal value, and the pin is the cubic: no nested
radical is needed anywhere.

## Lean state (2026-12-27, finished)

`Proof.lean` is the challenge file verbatim (its `module` header, `Circle`, `RegularPolygon`,
`Packing`, and the challenge's own statement of `cirinhep_2_optimal`) plus `public import
Mathlib.Tactic` and the proof. 1216 lines, no `sorry`, and

    #print axioms SquarePacking.cirinhep_2_optimal
    -- 'SquarePacking.cirinhep_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

Judge, run in this sandbox against the pinned checker with the pinned toolchain:

    python3 tools/judge_lean.py cirinhep 2 optimal <Proof.lean> --value '<record value>' \
      --no-sandbox --mathlib lean/
    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron,
     lean4lean, nanoda", "details": ""}

The pinned data snapshot (`b7dd06b0`) predates `cirinhep/2`, so the judge refuses to pick the value
from its own copy — hence `--value`, read from the live record `data/records/cirinhep/2.json` at
`main` (`best.value` is exactly the string above, `best.trivial = true`, `best.proved = null`).
The receipt is `receipts/judge.json`.

### What closed, and how

`hep_width` is proved, and the route is the pentagon's, with one structural change: the normals and
vertex directions are indexed by **integers** (`Nz m = dir (2 pi m / 7)`, `Vz m = dir (2 pi m / 7 +
pi / 7)`) and the `Fin 7` versions are the integer ones unfolded once (`Nvec_succ`,
`Nvec_add_two`, `Nvec_sub_one`, each `fin_cases` plus `Nz_period`). That makes the two recursions

    Nz_step      : Nz (m + 2) = 2 cos (2 pi / 7) • Nz (m + 1) - Nz m
    Nz_step_back : Nz (m - 1) = 2 cos (2 pi / 7) • Nz m - Nz (m + 1)

plain algebra on `ℤ`, with no `Fin` wraparound to case split — this is the part that was open.

Everything else follows from five lemmas about the single function `dir θ = (cos θ, sin θ)`:
`dir_period`, `dir_add` (the bisector formula, from `Real.cos_add_cos` / `Real.sin_add_sin`),
`dir_step` (the recursion, from `Real.cos_add` / `Real.cos_sub`), `dir_dot` (`cos (a - b)`) and
`dir_det` (`sin (b - a)`). No heptagon index is ever evaluated by hand.

Three devices worth keeping:

* **`rho >= 0` from three constraints**, not from `sum_i n_i = 0` and not from a sum over `Fin 7`:
  sides `3` and `4` have `cos (6 pi / 7) = cos (8 pi / 7) = -cos (pi / 7)` and opposite sines, so
  adding them gives `-cos (pi / 7) * x 0 <= rho`, which together with `x 0 <= rho` (side `0`) gives
  `0 <= rho (1 + cos (pi / 7))`. That replaced the pentagon's `Nvec_sum` entirely.
* **The diagonal bound without a 49-case pair enumeration**: for `a, b` unit, the hypothesis needed
  is `cos (6 pi / 7) <= cos (a - b)`, which for the seven vertex directions is
  `cos (2 pi t / 7) >= cos (6 pi / 7)` with `t = |p - q| <= 6`. `cos_seven_step` proves that for
  every `t : ℕ` with `t <= 6` by `by_cases t <= 3` and, in the other case, the complementary step
  `7 - t <= 3` together with `Real.cos_two_pi_sub` — 7 cases, not 49.
* **The arrangement**, at the ends of the longest diagonal of the eroded heptagon:
  `cen0 = (R cos (pi / 7), R sin (pi / 7))` and `cen1 = (-R, 0)` with `R = 1 / sin (3 pi / 7)`.
  `cen0` is tight on sides `0` and `1`, `cen1` on sides `3` and `4`; `dist cen0 cen1 = 2` follows
  from `sin² (3 pi / 7) = (1 + cos (pi / 7)) / 2`. The seven side checks for `cen0` are the seven odd
  multiples of `pi / 7` (`cos_odd_pi_div_seven`, 7 branches), those for `cen1` are `cos_seven_step`.

### Lean edges, all new

* `simp only [dir, pt_zero, …]` does **not** reduce `(pt a b) ⟨0, ⋯⟩`; full `simp [dir, pt, …]`
  does. Every coordinate proof here is `ext k; fin_cases k; simp [dir, pt, <trig lemma>]`.
* `Real.cos_le_cos_of_nonneg_of_le_pi (hx : 0 ≤ x) (hy : y ≤ π) (hxy : x ≤ y) : cos y ≤ cos x` is
  the *decreasing* direction: to get `cos (6 pi / 7) <= cos |d|` the instantiation is `x = |d|`,
  `y = 6 pi / 7` (with `|d| <= 6 pi / 7`), not the other way round.
* `Real.cos_two_mul'` in this Mathlib is `cos (2x) = cos x ^ 2 - sin x ^ 2`, not `1 - 2 sin ^ 2 x`.
* `le_or_lt` is not in scope from these imports; `by_cases` works everywhere.
* `nlinarith` will not turn `3 s - 4 s ^ 3 = s (4 c ^ 2 - 1)` out of `c ^ 2 + s ^ 2 = 1`: it needs
  the product as a hint, `have : s * (c ^ 2 + s ^ 2) = s`.
* A statement about an angle has to use the cast shape the goal has: after `Nvec`, `Nz`, `dir`
  unfold, the index arrives as three casts (`Fin → ℕ → ℤ → ℝ`), so a `show ... = ...` in those
  terms will not match; a bridging lemma `Vvec_angle`, stated with `((j : ℕ) : ℝ)`, is what makes
  the `rw` fire.
* `field_simp` closes `y / y = 1` only if the non-vanishing is in context or is `inv_mul_cancel₀`;
  for `R7 * sin (3 pi / 7) = 1` write `rw [R7, one_div, inv_mul_cancel₀ (ne_of_gt sin3_pos)]`.
* The closing identity, cleared by `c * (4 c ^ 2 - 1)`, is
  `c (4c²-1) E - (2 s (4c²-1) + 2 c) = (8c³-4c²-4c+1) * (-8c²s + 4c² + 2s)` — a `ring` identity
  times the cubic, exactly as the notes predicted; then `field_simp` finishes the division.
* `change dot (Nvec k) cen0 + 1 <= …` after `fin_cases i` on `Fin 2`: `cen 0` is `![cen0, cen1] 0`
  and `cen_zero` is stated for the literal `0`, which `fin_cases` does not produce.

### Status

`kind = "lean-proof"`, `status = "verified"`, `verify.proofs = ["Proof.lean"]`,
`verify.receipt = "receipts/judge.json"`, `submit.status = "none"` — and it stays that way: the
record is `best.trivial = true`, so the deposit gate refuses it as `best.trivial` (the pentagon's
outcome, for the same reason). The value of the thread is the template: this is the first odd `k`
whose cosine has no nested-radical form, and the only non-generic input is the pinned cubic.

### Branch and commit

`staging`; `Proof.lean` at `bae26d9` (`bae26d97e3e2632bc593e3d1d2702ebe341788b4`), sha256
`7dddeb0ad866cb90004c235132e58b8ba9656d8d3059f8be9cade7c4f30fb95c`, 1216 lines. Pushed without
force (`394eb9b..fab624d`, after a rebase-pull), and the file was checked present and byte-identical
in a clean clone of `origin/staging`. The pushed tree also carries `receipts/judge.json` and the log
entry in `tasks/log/2026-12-27.md`.

## T013: the deposit path, dry run (2026-12-27)

No proof changed; this is the deposit verdict for the thread, recorded where the proof lives. The
proof landed on `staging` while this task ran, so an earlier cut of the T013 transcript still read
this thread as a draft; the state below is the pushed one.

* **Record.** `cirinhep/2` is `best.trivial: true` with no `fills`, so
  `python3 -m tools.deposit cirinhep-2-optimal` refuses it on `best.trivial`.
* **And internal.** `submit.status = "none"` — the gate says "nothing to deposit" as well, which is
  why the thread carries no certificate and no `contribution.json`; a certificate would have nothing
  to attach to while the record is trivial.
* **Judge.** `receipts/judge.json` accepted: *checked by Lean default, Lean paranoid, con-leche,
  con-ron, lean4lean, nanoda*; its axiom list is `[propext, Classical.choice, Quot.sound]` for
  `#print axioms SquarePacking.cirinhep_2_optimal`. Not re-run in this session.
* **Not sent.** `submit.status` stays `none`; no account key was used.
* **Branch and commit.** `staging` `5560ae0`; the transcript is `labs/t013-deposit-dry-run.md`. A
  clean `--depth 1` clone of `staging` at that commit carries this `Proof.lean` (md5
  `6531afc09643cb900a8de6e382c39454`), the theorem exactly once, `grep -c sorry` = 0.


## T012: the pushed proof re-checked (2026-12-27)

This session's task was the file's last `sorry`, `hep_width`. It was already closed: T008 (`bae26d9`)
landed the whole case, and nothing here was re-proved. What was done instead is an independent check
of the pushed file, in a container that had neither Lean nor the checker (elan with
`--default-toolchain none`, `PackingArena-Verify` at `b7dd06b0`, `lake exe cache get`):

    lake env lean Proof.lean                        -- no error, no warning
    #print axioms SquarePacking.hep_width           -- [propext, Classical.choice, Quot.sound]
    #print axioms SquarePacking.cirinhep_2_optimal  -- [propext, Classical.choice, Quot.sound]

    tools/judge_lean.py cirinhep 2 optimal Proof.lean --value '<record value>' \
      --no-sandbox --mathlib lean/
    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron,
     lean4lean, nanoda", "details": ""}

`Proof.lean` sha256 `7dddeb0ad866cb90004c235132e58b8ba9656d8d3059f8be9cade7c4f30fb95c`, 1216 lines,
no `sorry`. `T008-ARENA-H5Q2Z` is `done`.

One number to keep for any lane that reuses the *raw* `Vvec = Nvec j + Nvec (j+1)` — of length
`2 cos(pi/7)` — instead of the normalised `Vvec` this file defines (`NV : Nvec j + Nvec (j+1)
= 2 cos(pi/7) • Vvec j`): the support bound then needs the constant `1 + cos(2 pi/7) = 2 cos^2(pi/7)`
on the left, not `cos(pi/7)`. With `cos(pi/7)` the diameter step gives only
`rho >= 1/(2 sin(3 pi/7)) = 0.5129`, short of the `0.9241` the record needs. The `hepincir/2` lower
bound, which wants the heptagon's own width, is the place that would meet this.

### Branch and commit (T012)

`staging`; the proof itself at `bae26d9`, this re-check at `e592d57`
(`e592d5766976b734025e38d92fa51ae626927627`), pushed without force (`6512295..e592d57`). A clean
`git clone --depth 1 --branch staging` at `e592d57` carries `Proof.lean` (sha256 `7dddeb0a…`, 1216
lines, `theorem hep_width` once, `grep -c sorry` = 0), `thread.toml` (`kind = lean-proof`,
`status = verified`), `receipts/`, and this file. `python3 -m tools.theorums lint`: 61 threads, 0
invalid; `creadev-tasks check tasks`: PASS (17 tasks, 5 open).

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.cirinhep_2_optimal
    -- 'SquarePacking.cirinhep_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinhep 2 optimal Proof.lean --value '-2-4*cos(pi/7)+8*cos(pi/7)*cos(pi/7)+8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `6531afc09643cb900a8de6e382c39454`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `7dddeb0ad866cb90004c235132e58b8ba9656d8d3059f8be9cade7c4f30fb95c`):

    #print axioms SquarePacking.cirinhep_2_optimal
    -- 'SquarePacking.cirinhep_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py cirinhep 2 optimal Proof.lean --value='-2-4*cos(pi/7)+8*cos(pi/7)*cos(pi/7)+8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)' --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
