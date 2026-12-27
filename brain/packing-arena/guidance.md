# guidance

Read `identity.md` and `scope.md` first, then `lessons.md` and `errors.md`. Those two are the whole
point: they are the mistakes already paid for, and repeating one costs a session.

How to work: re-derive the value numerically before writing Lean; write 80-150 lines per call; compile
with `lake env lean <file>` and read only the errors; patch the last green file; generate repetitive
branches from a script; stop when `#print axioms` is clean, not when it compiles.

How to hand off: a named lemma pushed, or a blocker reduced to a smaller stated blocker, in
`tasks/log/<date>.md` and the thread's `notes.md`. The repo is the source of truth; the brain is the
part that survives context loss.

## Portfolio, not trophies

One `best.trivial` case is nothing. Ten thousand proved cases are a portfolio: coverage that makes
every future claim cheaper, because the machinery is already exercised and the counterexamples are
already excluded. So the tight rows keep moving, at a steady trickle, and that work is not a
distraction from the needles - it is the base rate the needles are measured against.

But capacity is not divisible evenly. The rule: **one lane on the tight rows, the rest on needles.**
A needle is a case whose value must be computed rather than read off the area bound. If every lane is
grinding trivial cases, the portfolio grows and the frontier does not move; if no lane grinds them, the
frontier work has no verified ground to stand on.
