# goals

Current milestone (met 2026-12-27): the four stateable `cirin*/1` cases proved as `IsLeast` over
`{s | Nonempty (Packing 1 (Circle 1) (C s))}`, axioms clean, judged — `cirincross/1 = sqrt 2`,
`cirinl/1 = (2 + sqrt 2)/2`, `cirint/1 = 8/5`, `cirinhep/1 = 2 tan(pi/7)`. The fifth,
`cirincir/1 = 1`, has `fills: true` and cannot be stated: the arena refuses any proof of it. None of
the four earns a credit (`best.trivial: true`), so nothing was deposited. Then, in order:

1. `cirinoct/2` — even-gon strip argument, `cos_pi_div_eight` is already in Mathlib;
2. `cirinpen/2` — diameter bound by support function, then the arrangement at `(rho, 1/(2 cos(pi/5)))`
   and `(-1/sin(2 pi/5), 0)`, then the closing algebra;
3. `cirinhep/2` — `cos(pi/7)` carried as an opaque constant with its cubic relations;
4. `cirincross/2`, `cirinl/2`, `cirint/2` — the four diagonal clauses *(done 2026-12-27)*;
5. the area-tight tier (~500 exact fillings: one area lemma plus one parametric tiling per family);
6. `triinsqu` 5..15 — needs an exact value before any proof.

Already done and reusable: `library/sweep.lean`, the two-piece machine. Two unit disks fit in any
set `S` iff two points of the rounded erosion are two apart. No convexity. Every `cirin*/2` case is a
diameter computation on top of it.
