# mycelium-sync is a relay that breaks four of its own rules

## Question

`dhaupin/mycelium-sync` is a self-hosted Gistory relay whose `AGENTS.md` fixes four rules: pin the
relay by commit, record any vendored divergence in both `THIRD_PARTY_NOTICES.md` and `DEPLOY.md`,
keep `npm run check` and `npm run relay:migrate:check` green, and keep credentials out of the tree.
Where does the tree contradict those rules, today, at `main` (`d4c96de`)?

## Hypothesis (written before the run)

*Every rule holds, except where an unrecorded edit, a failing check on a declared runtime, a
credential-shaped string, or a schema/migration mismatch puts the tree at odds with its own
`AGENTS.md`, `THIRD_PARTY_NOTICES.md`, or `DEPLOY.md`.*

What would refute the audit: a clean run of both gates with no drift against the pin, no
credential-shaped string, and pins that match the shipped dependency.

## Method

1. Reconstruct the relay pin. `THIRD_PARTY_NOTICES.md` and `DEPLOY.md` both name
   `dhaupin/Gistory` `v1.2.0`, commit `27125938`. The annotated tag object is `63703dec`, which
   resolves to commit `27125938`, so the pin is internally consistent; checked that commit out as a
   worktree.
2. Diff every vendored file the notice names (`functions/sync/`, `functions/_shared/`,
   `functions/api/health.ts`, `migrations/`, `schema.sql`, `scripts/db-*.mjs`) against `27125938`.
3. Run both required gates after a clean `npm ci` (`npm run check`,
   `npm run relay:migrate:check`) on the default runner (Node 24.22.0 / npm 12.2.2).
4. Re-run `npm run relay:migrate:check` on Node 20.19.0, the minimum `engines.node` and `DEPLOY.md`
   declare.
5. Sweep tracked files for credential-shaped strings (UUIDs, GitHub/Slack/anthropic-style token
   prefixes, PEM private-key headers, long base64 runs).

## Result

Both gates pass on the default runner. Four real contradictions remain; each is filed as one issue
with the exact command and output. No fix was made and nothing was pushed to `mycelium-sync`.

### Break 1 - vendored `_shared` code edited, no notice (issue #10)

`functions/_shared/sync.ts` and `functions/_shared/guards.ts` differ from `27125938`: they add
`databaseFromEnv` / `D1BindingEnv` so the relay also accepts `MYCELIUM_SYNC` / `MYCELIUM_SYNC_DB`.
`THIRD_PARTY_NOTICES.md` marks only `functions/api/health.ts` as `(modified)`; `DEPLOY.md` Pins says
"the three `_shared` modules are copied from that commit". The other vendored files
(`push-fanout.ts`, all four `functions/sync/*.ts`, both `scripts/db-*.mjs`) are byte-identical.

### Break 2 - `schema.sql` / `migrations` drift, no notice (issue #11)

The pin has `migrations/0014_payment_ledger_append_only.sql` and two `payment_ledger` triggers in
`schema.sql`. This tree has neither (`grep -c TRIGGER schema.sql` -> 0 vs 2 at the pin). The parity
check in `scripts/db-migrate.mjs` only compares `type IN ('table','index')`, so it cannot see a
trigger difference; `relay:migrate:check` stays green while the append-only guarantee is gone.

### Break 3 - a required check fails on the declared minimum Node (issue #12)

`engines.node` is `>=20.19`; `DEPLOY.md` says "Node 20.19 or newer". On Node 20.19.0,
`npm run relay:migrate:check` exits 1 with `Received protocol 'bun:'` because `openSqlite()` needs
`node:sqlite` (Node >= 22.5) and falls back to `bun:sqlite`. CI runs Node 22, which hides it.

### Break 4 - recorded coreforge pin is stale (issue #13)

`THIRD_PARTY_NOTICES.md:34` and `DEPLOY.md:145` say coreforge `1.10.4`; `package.json`,
`package-lock.json`, the installed package, and `.coreforge/stamp.json` are all `1.11.0`. Issue #8
("adopt 1.11.0") bumped the dependency but not the pin documents.

### Observed, not filed

`migrations/` carries three `0005_*` files; the runner keys the ledger by name and sorts by
filename, so apply order is deterministic today and parity is green, but the `NNNN` prefix no longer
orders uniquely. Recorded as a latent risk, not a current contradiction.

### Checked and clean

No credential-shaped string in tracked files; the only long-hex hits are SHA-256 stamps in
`.coreforge/stamp.json`, and the `GS1-...` strings in the web pages are documentation placeholders.

## What this supports

The relay is a break hunt, not a Lean proof: the deliverable is a reproducible list of the places
the tree contradicts its own rules, one issue each, with the command that shows it.

## Caveats

The Node 20 failure is proven on Node 20.19.0 specifically; other 20.x will behave the same because
`node:sqlite` is absent throughout. The vendored diffs assume `27125938` is the intended pin, which
the notice and `DEPLOY.md` both state.

## Session receipt

- What closed: four issues filed against `dhaupin/mycelium-sync` (#10, #11, #12, #13), no fix and
  nothing pushed to that repo; this thread, `tasks/MYC.md`, and the log entry record the hunt.
- Gates: `python3 -m tools.theorums lint` -> 61 threads, 0 invalid; `creadev-tasks check tasks` ->
  PASS (17 tasks, 5 open, 0 problems). `theorums check relay-break-hunt` -> exit 0 (design: 5
  invariants, 4 refutations).
- `#print axioms`: not applicable, no Lean file ships here. No Lean judge result either; the gate
  verdicts are the two `npm` runs (`check`, `relay:migrate:check`) green on Node 24.22.0 and the
  Node 20.19.0 failure in issue #12.
- Branch and commit: `staging` at `34adef8c276830e0f203708d65cb57bc9fec8051` (`34adef8`), pushed as
  `441e2c3..34adef8` after one rebase (conflict only in `tasks/log/2026-12-27.md`, both entries
  kept), never force.
- Clean-clone verified: `git clone --depth 1 --branch staging` at `34adef8` carries
  `tasks/MYC.md`, `thread.toml`, `notes.md`, `receipts/design.json`, the row `T017-MYC-WCDSG`, and
  all four issue refs. This note is the commit after `34adef8`.
