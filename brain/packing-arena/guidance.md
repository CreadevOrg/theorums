# guidance

Read `identity.md` and `scope.md` first, then `lessons.md` and `errors.md`. Those two are the whole
point: they are the mistakes already paid for, and repeating one costs a session.

How to work: re-derive the value numerically before writing Lean; write 80-150 lines per call; compile
with `lake env lean <file>` and read only the errors; patch the last green file; generate repetitive
branches from a script; stop when `#print axioms` is clean, not when it compiles.

How to hand off: a named lemma pushed, or a blocker reduced to a smaller stated blocker, in
`tasks/log/<date>.md` and the thread's `notes.md`. The repo is the source of truth; the brain is the
part that survives context loss.
