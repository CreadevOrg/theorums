# lessons

* For an even-sided regular polygon the six-or-eight strip inequalities are enough, because the
  normals come in opposite pairs. For an odd one they are not: the pentagon's constraints are
  one-sided, and `|n_0 . (c_1 - c_0)| = 1.90 > 2 rho = 1.70` in the true arrangement. Odd polygons go
  through the support function.
* The sharp constant for a pentagon width comes from `(v_i - v_j) . u <= |v_i - v_j| <= 2 sin(2 pi/5)`
  with Cauchy-Schwarz: the diagonals are the longest chords. Ten pairs, not ten sectors.
* Generate repetitive Lean (sides, sectors, vertex pairs) from a script instead of hand-writing it.
* Patch the last green file. Never re-assemble a file from pieces after a bad edit.
* A green compile is not a milestone. `#print axioms` clean is.
* `Mathlib` has `cos_pi_div_five` and `cos_pi_div_eight`, and no `sin_pi_div_five`: square,
  `nlinarith`, take the positive root.
* `sqrt (a/16) = sqrt a / 4` is not `Real.sqrt_div_self` (that is `sqrt (x/x) = 1`); square both sides
  and use `Real.sqrt_sq`, keeping `rw [<- hsq, Real.sqrt_sq (by ...)]` on one line.
* `P.disjoint (by decide : (0 : Fin 2) != 1)` must be given an explicit type or it stays a beta-redex
  and nothing rewrites. Open `Disjoint` with `Set.disjoint_left`.
* Build the two centres with `Fin.cases x (fun _ => y)`, not an `if`, so `Fin.cases_zero` and
  `Fin.cases_succ` do the reductions.
* An odd polygon needs no sector case split at all. Take the vertex direction `j` that maximises
  `u . V j`; then `0 <= u . (V j - V (j+1))` and `0 <= u . (V j - V (j-1))` are exactly the two cone
  conditions on the Gram coefficients of `u` over the adjacent normals. Securing that needs
  `N (j+2) = 2 cos(2 pi/5) N (j+1) - N j` (the fifth-root recursion) and `N j + N (j+1) = 2 cos(pi/5) V j`.
  This is why `cirinpen/2` closed without the five-sector trigonometry the plan feared.
* `rho >= 0` is a step, not a convention: sum the polygon's constraints and use `sum_i n_i = 0`.
  Without it the step `rho * spread <= rho * diagonal` has no reason to hold.
* State a support bound division-free (`cos * (u . x) <= rho * (u . V)`) so every later step is
  `linarith`; `field_simp` inside a chain of inequalities costs a rewrite per fact.
* `nlinarith` never multiplies a hypothesis by a variable, so a fact about `C^2` cannot reach a goal
  containing `(sqrt 5 - 1) * C^2`. `field_simp`, then `rw` the squared-root lemma, then `nlinarith`.
  And `field_simp` normalises `2 * sqrt 5` to `sqrt 5 * 2`: state that lemma in the normalised shape.
* `fin_cases` puts `⟨0, ⋯⟩` in the goal, which no lemma stated for `(0 : Fin n)` matches; `show` the
  statement with the literal index first. `(j + 1) + 1 = j + 2` is not `rfl` even though
  `(4 : Fin 5) + 1 = 0` is: one `fin_cases j <;> rfl` bridge lemma.
* A whole environment can be rebuilt without compiling Mathlib: elan `--default-toolchain none`,
  the arena clone at the pin, `lake exe cache get`, then `judge_lean.py --mathlib <that lean/>`.
  Ten minutes and 7.7 GB, and the judge is reproducible on a fresh container.
* A packing gives exactly two facts: the centre is in the container, and every point outside it is at
  least one from the centre. With those two, a bound on a single circle is a finite set of witness
  points and nothing else — no limit, no boundary argument. The container is open, so a point on the
  border is already outside, which is what makes `(0, c 1)` and `(c 0, 0)` legal witnesses.
* An odd regular polygon needs `sum n_i = 0`; Mathlib has no such lemma, and telescoping
  `2 sin(pi/k) cos(2 pi i/k)` with `Finset.sum_range_sub` is the cheap formalisation. Even polygons
  keep the strip argument, because their normals come in opposite pairs.
* `hcorner : forall s t, (s = 1 or s = -1) -> ...` with `rcases le_total 0 (c 0)` beats `Real.sign`,
  and beats summing the four corner constraints: the sum gives `s >= 1` where the sign-matched corner
  gives `s >= sqrt 2`.
* Take the value of a case from the record, however ugly the closed form: `heptagon/1` is
  `8 sin + 8 sin cos - 16 sin cos^2`, and the tidy `2 tan(pi/7)` is a lemma, not a statement.
* The arena will publish a Lean proof into a `trivial` record (`merge_contribution` says so), and the
  record credits nobody for it: five of the eight records with a `best.proved.lean` are trivial. So
  "would the site take it" and "does it earn anything" are different questions, and the deposit gate
  (`projects/packing_arena/deposit.py`) answers both before anything is sent. Read the live record;
  a `verdict` inside the certificate is a judge receipt when the thread has none.
* The even-gon strip constant is `4 - 2 sqrt 2` for the octagon, and it comes out of three facts
  about `a = |dx|, b = |dy|, M = 2 rho`: `a <= M`, `b <= M`, and `a + b <= sqrt 2 M` (the larger of
  `|dx + dy|` and `|dy - dx|` is `a + b`). Split on `b <= (sqrt 2 - 1) M`: below it the two squares
  are `M^2 + (sqrt 2 - 1)^2 M^2`, above it `a <= sqrt 2 M - b` turns the bound into
  `(b - (sqrt 2 - 1)M)(b - M) <= 0`, which is free. Sharp at `(M, (sqrt 2 - 1)M)`, a normal
  direction. Same shape as the hexagon's `4/3 h^2`, one more normal.
* An even polygon's erosion has its vertices along the *original's* normals, so the extremal pair of
  centres are `±(rho, (sqrt 2 - 1) rho)` — no trig in the arrangement at all if you write
  `rho = sqrt(2 + sqrt 2)/2`. The distance then collapses with `(2 + sqrt 2)(4 - 2 sqrt 2) = 4`.
* `Mathlib` has no `tan_pi_div_eight` (it has `tan_pi_div_four`, `_three`, `_six`). Get `sqrt 2 - 1`
  from `Real.tan_two_mul` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan`) at `pi/8`:
  `2t/(1-t^2) = 1`, so `(t+1)^2 = 2` and `t > 0` picks the root. `field_simp at h` needs
  `1 - t^2 != 0`, which is a one-line contradiction with the same `h`.
* `RegularPolygon k s` writes `Real.pi / ↑k`, so a support lemma stated with `Real.pi / 8` will not
  `rw` in a goal that came straight from the membership. State it with `(8 : ℕ)` (or restate with
  `simpa`) — `rw` matches syntactically, not up to `Nat.cast_ofNat`.
* A gate that checks the record last drops the refusal it found first. The deposit gate collected
  `best.trivial` and then returned early from the payload or certificate step, so the one reason
  that decides everything never reached the transcript (`cirinoct/2`). Read the record first, keep
  its refusals in a list, append the later ones; never `return` over a reason already known.
* A record's `best.value` can be a rounded decimal *below* the exact value (`cirinoct/2` is
  `1.593793989477`, and the thread's exact form is `6.3e-13` lower). `records.compare_values` decides
  equality; when it says no, the payload must carry the record's text, not the exact form.
* Nothing in the arena credits a proof of a `best.trivial` case, and its `merge_contribution` will
  publish one happily. The `best.trivial`/`best.fills` refusal is ours; keep it in one function
  (`record_refusals`) and let every reader call it, or two readers give two answers.
* A plan's arrangement needs **every** vertex distance, not the extreme ones: the heptagon's
  shared-side equality case has radii `1/2, 1.3688, 1.9743, r+R`, and the first draft of the plan
  listed only the first two and the last. A containment argument is a check of all seven vertices,
  so the note that a reader will turn into Lean has to carry all seven.
* A classification is only a classification if it is total: print the per-family accounting and check
  that the buckets add up to the number of cases you started with (35 904 here). `labs/classify.py`
  also writes one row per case with `--csv`, which is what makes "for each case" checkable rather
  than an aggregate claim. The numeric `ratio = 1` rule never fires on its own — `trivial` already
  covers those 4 262 — so an unexplained bucket is a bug in the flag, not in the data.
* The record's certificate and the plan's arrangement are two different objects: `hepincir/2`'s
  certificate nests the two heptagons (centres `±r`, one turned by `−0.2282` rad), while the plan uses
  a shared side. Both are valid at the same radius, so the certificate corroborates the value without
  being the equality case you formalise.
