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
