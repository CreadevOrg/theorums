# Resume here

Read this file, then `threads/packing-arena/strategy.md`, then the active thread's `notes.md`.
Nothing else. Do not re-read the Lean heads; they are on disk in `/workspace/build/`, and the four
`cirin*/1` heads are in their threads as `Proof.lean`.

## Where we are

Proved and pushed: **`library/sweep.lean`** — `Nonempty (Packing 2 (Circle 1) S) ↔ ∃ x y, x ∈ erode S ∧
y ∈ erode S ∧ 2 ≤ dist x y`, for any `S`, no convexity. Every `cirin*/2` case is now a diameter
computation. `cirinhex/2` is proved, certified, submitted (payload 17594), arena still says
`proved: None`.

## The current milestone (met 2026-12-27)

The four stateable `cirin*/1` cases are proved as `IsLeast`, axioms clean, and judged —
`cirincross/1 = √2`, `cirinl/1 = (2+√2)/2`, `cirint/1 = 8/5`, `cirinhep/1 = 2 tan(π/7)`; threads
`cirin{cross,l,t,hep}-1-optimal/`. The fifth, `cirincir/1 = 1`, has `fills: true` in its record and
`python -m packing_verify.lean cirincir 1 optimal` refuses it ("no proof is needed"), so it can never
be a thread. All four records are `trivial: true`: the proofs earn nothing, and nothing was sent.

The three non-convex unit containers at `n = 2` are proved, judged and pushed too (commit `3c78a97`):
`cirincross/2`, `cirinl/2`, `cirint/2`, all `2`, threads `cirin{cross,l,t}-2-optimal/`. None is a
width argument. The cross needs the four diagonal clauses (one per inner corner) plus the arm step
`s/2 ≤ |c 0| ⇒ s ≥ 2`, leaving `|c 0| + |c 1| ≤ s - 1` per centre; the L-tromino's erosion below two
is a square of side `s - 1`; the T-tetromino is the cross minus its upper square, so it inherits the
cross bound and only needs its arrangement.

The environment had been rebuilt: `~/.elan` was empty and `/workspace/checker/lean` had to be
rebuilt, and the theorums repo re-cloned. Setup that works: `curl -sSfL -o elan.tar.gz
https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz`,
`tar xzf` and `./elan-init -y --default-toolchain leanprover/lean4:v4.37.1`, then `lake exe cache get`
inside the checkout (`/workspace/verify/lean`, symlinked or copied to `/workspace/checker/lean`).
`npm install @creadev.org/tasks` into `/workspace/tooling` gives `creadev-tasks` back.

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
as an opaque constant, both now pushed by the hepincir lane → area-tight bulk tier (~500 exact
fillings) → `triinsqu` (needs an exact value first).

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

## Night shift state (2026-12-27, EST small hours)

The lab runs itself now; a cold session only has to check three things.

- **Heartbeat**: OpenHands Cloud automation `theorums tick (packing-arena lanes)`, id
  `33ea8a31-e6e4-4b8f-ba2e-65684744dabb`, **hourly** (`0 * * * *` UTC), clones `staging`, runs
  `python3 tools/tick.py --apply`, commits and pushes `brain/packing-arena/ticks.md`.
- **Queue**: `brain/packing-arena/queue.json` is the plan; `tools/tick.py --apply` rotates any lane that
  is not running onto its next job. An empty queue means the night shift stops cleanly - refill it.
- **Lanes**: `brain/packing-arena/lanes.json` - five profiles, reused forever, one shift each. `None` in
  the status column means the shift is gone from the API, not that the lane failed; harvest it.
- **Gate**: `sh tools/gate.sh` must be green (lint, task store, `.this` doctor, keystone content). The
  keystone record is generated: `.gitattributes` marks it `merge=ours`, regenerate after every pull.

Where the work stands: `cirinpen/2`, `cirinoct/2` and the `cirin*/1` row are proved and judged;
`cirinhep/2` has `cos7_box` proved and `hep_width` open; `labs/needles.py` computes the haystack over
36,574 records (31,108 open) and `brain/packing-arena/haystack.md` is the ranked map to work from.

Read order for a new session: this file, then `HUMANS.md`, `DEPLOY.md`, `brain/packing-arena/haystack.md`,
then `python3 tools/lanes.py status`.
