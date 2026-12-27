# errors

* I claimed the cross, L-tromino and T-tetromino at `n = 2` would be width arguments. They are not: a
  single unit disk already fits in a cross of side `sqrt 2`. I corrected it in `strategy.md` before
  writing any Lean, which is the only reason it cost nothing.
* I planned the pentagon as "ten sectors of trigonometry" when the honest route was the support
  function and a ten-pair check. The plan was wrong, the arithmetic was right.
* I rebuilt `sweep.lean` twice from assembled pieces after a botched Python edit, when patching the
  last green file would have been one call.
* I hand-minted a task key with an `L` in the nonce; the store validator rejected it. Mint keys with
  a nonce from the unambiguous alphabet, or let `creadev-tasks add` mint them.
* I treated "the arena says `trivial`" as "the value is provable cheaply". `cirinhex/2` was trivial
  and still needed the erosion method; `triinsqu` is not trivial and has no proof in the literature.
* I first "proved" the cross bound by summing the four inner-corner constraints, which gives only
  `s >= 1`; the sharp `sqrt 2` needs the corner matched to the sign of each coordinate. The sum looked
  clean and was wrong by a factor, caught only by writing out the arithmetic.
* I wrote the T-tetromino arrangement with linear coordinate bounds and the argument did not close: at
  `s = 8/5` the disk at `(0,-s/8)` reaches `|q 0| = 0.9`, `|q 1| = 1.0`, where both coordinates exceed
  `s/2` and the linear bounds are useless. The arm condition needs the quadratic step
  `(q 0)^2 + (q 1 + s/8)^2 >= s^2/4 + 9 s^2/64`, not two inequalities.
* `abs_lt_one_of_sq_lt_one (by nlinarith ...)` picks its implicit argument from the first atom the
  tactic can close, so it silently proved `|p 0| < 1` instead of the dot product I meant. Name the
  argument when the proof is a `by nlinarith`.
* I wrote `oct_support` from the hexagon's template with `field_simp` on
  `s / (2(√2-1)) = s(√2+1)/2` and it split on the sign of `s`, producing a side goal that is false
  for `s < 0`. `div_eq_iff` (denominator nonzero) plus a `calc` through `(√2-1)(√2+1) = 1` is the
  route; `field_simp` is not safe when the numerator is a free variable it can divide by.
* I stated the four strip bounds with `(c0+c1)/√2` and then needed `|c0 + c1| <= √2 M`, a conversion
  that cost two `mul_div_cancel₀` dances. Keeping the raw forms `c0*(√2/2) + c1*(√2/2)` from the
  eight `cos`/`sin` values all the way to `oct_bound`, and converting only inside it, would have been
  one place instead of three.
* I tried to have `nlinarith` derive `0 < √2` from `√2^2 = 2`. It cannot, and it is right: the
  negative root is a model. `Real.sqrt_nonneg`/`Real.sqrt_pos` has to be passed, every time.
* `creadev-tasks set|close|log` take the store only as `--dir tasks`; a positional `tasks` is read
  as the task key (`set: "tasks" is not a task key`) and they then look in `labs/tasks` and write a
  stray scaffold there. `add` and `check` *do* take the dir positionally. `fmt`/`index` after any
  `set`, or `check` reports `stale-index`.

