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
