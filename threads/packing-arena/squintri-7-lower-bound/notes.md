# Lower bound for seven squares in an equilateral triangle

The area bound: `n ≤ (√3/4) s²`, at `n = 7` giving `s ≥ √(28/√3) = 4.0207`. Weak against the
record `4 + 2/√3 = 5.1547`, and deliberately so: the point is the measure of the container,
which every route to the record needs. See `docs/prd-squintri-7.md` for the options.

## State: proved and judged

`Proof.lean` has no `sorry`. `judge_lean.py squintri 7 lower_bound Proof.lean --value
"sqrt(28/sqrt(3))"` returns accepted, checked by all six checkers (default, paranoid, con-leche,
con-ron, lean4lean, nanoda); the verdict is in `receipts/judge.json`.

The two lemmas that were open, now proved:

* `det_triMap`: read the matrix in `EuclideanSpace.basisFun (Fin 2) ℝ` (an `OrthonormalBasis`,
  `.toBasis` to pass it to `LinearMap.det_toMatrix`), where it is `[[3r, 3r], [√3 r, -√3 r]]`.
* `image_triMap`: `Set.ext`; forward by `nlinarith` on the three constraints, backward with the
  explicit witness `p = ((q₀ + 2r + q₁√3)/6r, (q₀ + 2r - q₁√3)/6r)`.

The rest:

* `mem_poly_iff`: the polygon as three half-planes.
* `volume_polygon`: `volume (RegularPolygon 3 (2√3 r)) = ofReal (3√3 r²)`, from
  `addHaar_image_linearMap`, `volume_tan_one` (area of the standard triangle, from the taninsqu
  thread) and the determinant.
* `area_le`: `n * volume (Square 1) ≤ volume (container)` for any packing, the same argument as
  the taninsqu thread.
* `polygon_empty_of_nonpos`: a triangle of side `≤ 0` is empty.
* `squintri_7_lower_bound`: from `7 ≤ 3√3 r²` and `s = 2√3 r`, square both sides.

## The two open lemmas

`image_triMap` is algebra: `triMap r p = (3r(p₀+p₁), √3 r(p₀-p₁))`, so the image of
`Tan 1 = {0 < p₀, 0 < p₁, p₀ + p₁ < 1}` is the triangle with vertices `(0,0)`, `(3r, √3 r)`,
`(3r, -√3 r)`; translating by `(-2r, 0)` gives vertices `(-2r, 0)`, `(r, ±√3 r)`, which is
`RegularPolygon 3 (2√3 r)` by `mem_poly_iff`. Both directions are `linarith` after unpacking
the three constraints; the work is the `Set.ext` plumbing, not the mathematics.

`det_triMap` needs a basis for `R2 = EuclideanSpace ℝ (Fin 2)` to read the matrix of `triMap r`.
Two routes: `LinearMap.det_eq_det_toMatrix` with a basis for the `WithLp` type, or transport the
map to `Fin 2 → ℝ` with `PiLp.volume_preserving_ofLp` (as `volume_square` does) and use
`Matrix.det_toLin'` plus `Matrix.det_fin_two` there. The second is probably shorter.

## Deposit

Contribution 13, status pending (sent 2026-12-24). The site may record it as nothing new,
because the bound is below the record; the artifact is the measure lemma, not the credit.

## Verification once closed

```
python3 tools/judge_lean.py squintri 7 lower_bound Proof.lean --no-sandbox --mathlib /workspace/checker/lean
python3 -m packing_verify.lean squintri 7 lower_bound --value "sqrt(28/sqrt(3))"   # statement
```

Then the deposit: `kind = "lower_bound"`, `bound = "sqrt(28/sqrt(3))"`, certificate from the
certify workflow, `submit.status` moved from `none` to `not-submitted`.

## Note on duplication

`Proof.lean` repeats the measure lemmas of the taninsqu thread (`volume_square`, `volume_line`,
`volume_tan_one`, `volume_image`) because a judged proof is a single self-contained file. When a
third thread needs them, factor them into a shared file and have the certify workflow append it.

## T016: re-verified from a clean clone (2026-12-27)

The committed `Proof.lean` was recompiled and re-judged from a fresh clone of `origin/staging`, not
from the warm tree and not from the earlier receipt. `lake env lean` on the committed bytes is clean
(exit 0, no error, no warning), `grep -c sorry` = 0, `grep -c native_decide` = 0, and

    #print axioms SquarePacking.squintri_7_lower_bound
    -- 'SquarePacking.squintri_7_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py squintri 7 lower_bound Proof.lean --value 'sqrt(28/sqrt(3))' --no-sandbox --mathlib lean/` at the
pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; the results table and task row `T018-ARENA-VFY13` landed in `f0b5e5f`, and
`Proof.lean` is byte-identical (md5 `bfd24be5aaf366e1d5fc0ff56b442984`) in a clean `--depth 1` clone of `origin/staging` at that
commit. No thread failed to reproduce. This note is the commit after `f0b5e5f`.

## T016, second run (2026-12-27): re-verified from a clean clone

The committed `Proof.lean` reproduces. Recompiled from a fresh `git clone` of `origin/staging`
(sha256 `4295cb2f397f343d8f9a63131c27d3c7fa113ce474c742980a2f589b9e16f30d`):

    #print axioms SquarePacking.squintri_7_lower_bound
    -- 'SquarePacking.squintri_7_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]

`tools/judge_lean.py squintri 7 lower_bound Proof.lean --value='sqrt(28/sqrt(3))' --no-sandbox --mathlib lean/`
at the pinned judge `b7dd06b055525e47f21297b41372210d041c6c44`:

    {"accepted": true, "reason": "checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda", "details": ""}

Branch `staging`; nothing changed in the proof and nothing was deposited.
**Pushed and clean-clone verified.** Branch `staging`, commit `3b779d65a3a1591503a88a2b2f2d94c7ae2e54be` (`3b779d6`),
pushed without force after one rebase over `aafa850` (no conflict). A fresh
`git clone --depth 1 --branch staging` at that commit carries this thread's `Proof.lean`,
sha256 byte-identical to the bytes compiled and judged here. This note is the commit after
`3b779d6`.
