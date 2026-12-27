# Resume here

Read this file, then `threads/packing-arena/strategy.md`, then the active thread's `notes.md`.
Nothing else. Do not re-read the Lean heads; they are on disk in `/workspace/build/`.

## Where we are

Proved and pushed: **`library/sweep.lean`** — `Nonempty (Packing 2 (Circle 1) S) ↔ ∃ x y, x ∈ erode S ∧
y ∈ erode S ∧ 2 ≤ dist x y`, for any `S`, no convexity. Every `cirin*/2` case is now a diameter
computation. `cirinhex/2` is proved, certified, submitted (payload 17594), arena still says
`proved: None`.

## The current milestone

All five `cirin*/1` cases proved with clean axioms, certified, deposited, pushed:
`cirincir/1 = 1`, `cirincross/1 = √2`, `cirinl/1 = (2+√2)/2`, `cirint/1 = 8/5`, `cirinhep/1`.
Do not report until this is met or one named blocker stops it.

## The loop (from AGENTS.md)

```
cd /workspace/checker/lean && export PATH=/workspace/.elan/bin:$PATH
lake env lean /workspace/build/<case>.lean 2>&1 | grep -E "error" -A 6 | head -30
```

Write 80-150 lines per call, patch only the failing tactic, generate repetitive branches with a
Python script instead of hand-writing them, keep the last green file as the base.

## Then, in order

octagon (`cirinoct/2`, even-gon strip argument, `cos_pi_div_eight` is in Mathlib) → pentagon
diameter + arrangement + closing algebra (plan in the thread's `notes.md`) → heptagon with `cos(π/7)`
as an opaque constant → `cirincross/2`, `cirinl/2`, `cirint/2` with the four-diagonal-clause lemma →
area-tight bulk tier (~500 exact fillings) → `triinsqu` (needs an exact value first).

## Crew

Vant brain at `/workspace/vant` (source checkout, `node bin/vant.js <cmd>`). Org `creadev`, dept
`packing-arena`, team `circles`; agents `pentagon-scribe`, `octagon-scribe` (prover) and `certifier`
(verifier). The memory that survives a context blowout is `brain/packing-arena/`, versioned here and
symlinked into `models/public/`. Read `identity.md`, `goals.md`, `lessons.md`, `errors.md` before
starting work, and write back what you learned before you stop.

## Ledger

`tasks/` is the store (`@creadev.org/tasks`): one lane file per workstream, `CORE.md`, `ARENA.md`,
`MYC.md`, and `tasks/log/<date>.md` append-only. Validate with

```
export PATH=/workspace/tooling/node_modules/.bin:$PATH
creadev-tasks check tasks && creadev-tasks list tasks
```

The CLI is installed outside the repo on purpose; the store is plain markdown and belongs in the
repo. `strategy.md` holds the reasoning and the numbers, `tasks/log` holds what a row's status cannot
say, and the arena is the authority on credits (`first_lean_proof`, `best_proof`, `lower_bound`).
