# Two unit circles need a square of side 2 + √2

`cirinsqu/2`, record `2+sqrt(2)`, and **no optimality proof is attributed** — `best.proved` is
null, so unlike `cirintan/2` the mathematical credit here is unclaimed as well as the Lean credit.
The arrangement is the diagonal, `(1,1)` and `(1+√2, 1+√2)`.

The proof is `cirintan/2`'s argument with a square instead of a tan, and it took one pass because
the lemmas carry over unchanged:

* `mem_circle_one`, `image_circle_one`, `coord_le_dist`, `dist_sq_eq` — same as `cirintan/2`.
* `contain_square`: the centre is at least one from every side, by pushing a point of the disk past
  each side. Four cases, but one `key` lemma does both directions of each coordinate: the
  "too far left/right" case uses the centre's own membership to bound the step.
* `two_centres_apart`: now stated for any container, since it only uses disjointness.
* `addLeft_subset_square`: a disk about a centre at least one from each side stays inside.
* The bound: both centres lie in `[1, s-1]²`, so each coordinate difference is at most `s - 2`,
  hence `4 ≤ dist² ≤ 2(s-2)²` and `s ≥ 2 + √2`.

`lake env lean Proof.lean`: 0 errors, 0 sorries.

## What this case is worth

`cirintan/2` was a formalisation of Xu's 1996 theorem. This one has no published proof on the
record at all — the value is classic and the argument is elementary, but as far as the arena's
ledger is concerned both the `best_proof` and the `first_lean_proof` slots are open.

That is the shape of the vein: **13 unproved cases with a circle as the piece at n ≤ 3**, and the
same containment-plus-separation argument covers the ones whose container is a polygon with
parallel sides. `cirincir/3` (1+2/√3) and `cirintri/3` (2+2√3) are the next two.

## The certification path took six runs

The mathematics was one pass; the judge took six. Each refusal was a real difference between the
judge's project and this one, now written into `AGENTS.md`:

1. `linarith` needed `√2 ≥ 0` supplied — the judge does not derive it.
2. `subst` inside a helper elaborated to a synthetic `sorry`, which the judge refuses.
3. `simpa` on an isometry application — replaced by the certified `shift`/`shift_apply` pattern.
4. An unused implicit parameter could not be synthesized there.
5. `dist_midpoint_left` was out of scope — it lives in `Mathlib.Analysis.Normed.Affine.AddTorsor`.
6. The constant comparison: definitions must be the challenge's own text, verbatim.

The lesson for the vein: the proof is the easy half, and the file's preamble should be the
challenge's from the start.

## Deposited

Sent on 25 December 2026, submission 3733, status `verified` within minutes, `review_note` empty.
The live record still shows `credits.proved: null`; the site publishes verified deposits on its own
schedule. Credit on a proof goes to the GitHub account that holds the repository, so it is
`CreadevOrg`, not the site account name.
