# Work in progress: cirintan/2

Not a thread yet: a thread needs `Proof.lean` and a payload, and neither exists. When the proof
compiles, promote this folder to `threads/packing-arena/cirintan-2-optimal/` with a `thread.toml`
of `kind = "lean-proof"`, `claim.kind = "optimality"`, `claim.value = "2+2*sqrt(2)"`, and
`claim.theorem = "SquarePacking.cirintan_2_optimal"`.

`statement.lean` was produced by the site's own generator, so it is the statement the judge will
use. `notes.md` has the Lean work list. `../../docs/proof-cirintan-2.md` has the mathematics.
