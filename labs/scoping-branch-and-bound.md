# Scoping the branch-and-bound route for squintri/7

Question: could a computer-assisted proof close the rotation half of `squintri/7`, and what would
it cost? Short answer: not as a next step. The measurements below are why.

## What was built

`labs/branch-and-bound.py`. Each square is `(cx, cy, t)` with `t = tan(θ/2) ∈ [0, tan 22.5°]`,
which covers every orientation and keeps every expression rational — no trigonometry anywhere,
which is what would make the arithmetic checkable in Lean. A box is pruned when a vertex is
provably outside the triangle or a pair is provably overlapping on every test axis.

## Three prune tests, and what each one taught

**Fixed axis set (8 directions).** Unsound. The control run at `n = 3`, side `3.2321` — a side
where a packing *exists* — "proved" infeasibility, because the real separating axis (an edge
normal that varies over the box) was not in the fixed set. Any sound test has to cover a whole
interval of axis directions, not a grid of them.

**Lipschitz slack.** Sound: prune only when the centre's penetration exceeds `L · radius`. It never
terminates, even at a gap of `0.13` below the optimum (`n = 3`, side 3.10: 400 000 boxes, still
running). Near the feasible frontier the violation at the centre is comparable to the slack, so no
box is ever discarded and the recursion descends forever.

**Grid of axes plus angular slack.** Sound, and still does not terminate: `n = 3` at side 3.10
processes 200 000 boxes in 6 s and leaves 27 alive, at side 3.23 leaves 13. The angular slack has
a floor set by the grid step, which is larger than the penetrations involved.

## Why it does not terminate: the dimensions do not shrink together

Inspecting the surviving boxes is the clearest evidence. For `n = 3` at side 3.10, after 60 000
boxes, a surviving box still has width `1.550 / 2.685 / 0.414` for one square and the *full*
`3.100 / 2.685 / 0.414` for the others. For `n = 7` at side 5.10 the survivors are at full width
in six of seven squares.

So the recursion halves a dimension or two and leaves the rest untouched, and the prune test
cannot fire while any parameter is still wide. Pruning needs *all* parameters small at once, which
makes the work exponential in the number of dimensions — 9 for `n = 3`, 21 for `n = 7`. Uniform
refinement at the resolution needed is `2^(21k)`.

## What a real attempt would need

Every one of these is substantial, and none of them is Lean work:

1. Analytic handling of axis intervals — bound the overlap over a range of axis directions exactly,
   by splitting at the angles where the extreme vertex changes, instead of a grid with slack.
2. Dimension reduction by theorem, not by search: symmetry, monotonicity, and the already-proved
   axis-parallel bound as a base case. Hosono's proofs for this family presumably rest on exactly
   this kind of structure.
3. A splitting rule driven by the constraint functions rather than the widest parameter.
4. Only then the Lean side: a certificate format, exact rational box arithmetic, and a checker.

## Conclusion

The interval-arithmetic route is real — Hosono's results exist — but it is a research project with
weeks of implementation and an uncertain box count, not something to start on the strength of the
`0.11` stability margin alone. The scoping run says the naive versions do not terminate even in 9
dimensions, and `squintri/7` needs 21.

Recommendation unchanged: park the rotation half, and put the next effort into the taninsqu family,
where hand proofs have a track record.
