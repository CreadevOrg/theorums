# MYC

One row per task. Column order is fixed and checked. `status` is one of
`todo`, `in progress`, `blocked`, `done`; `links` is space-separated
refs. What shipped belongs in `log/<date>.md`, not in a row.

| id | title | status | owner | updated | links |
| --- | --- | --- | --- | --- | --- |
| T017-MYC-WCDSG | T015-MYC: mycelium-sync break hunt against AGENTS.md, 4 breaks filed as issues #10-#13 | done | openhands | 2026-12-27 | dhaupin/mycelium-sync#10 dhaupin/mycelium-sync#11 dhaupin/mycelium-sync#12 dhaupin/mycelium-sync#13 |

## T015-MYC findings: `dhaupin/mycelium-sync` break hunt

Target: `dhaupin/mycelium-sync` at `main` (`d4c96de`, "adopt coreforge 1.11.0").
Relay pin claimed by the repo: `dhaupin/Gistory` `v1.2.0`, commit `27125938`.
No fixes were made and nothing was pushed to `mycelium-sync`; four issues were filed.

### Checks run (both required gates)

Ran after a clean `npm ci`, on Node 24.22.0 / npm 12.2.2:

- `npm run check` -> exit 0. coreforge: `36 gate(s) ran, 18 skipped`; `relay:typecheck` ok; `wrangler pages functions build` -> `Compiled Worker successfully`.
- `npm run relay:migrate:check` -> exit 0. `15 migration(s) applied to a fresh database cleanly`; `schema.sql matches the migration-built shape`.

So on the default runner both gates are green. The breaks below are the places the repo still
contradicts `AGENTS.md`, its own pins, or a runtime it declares support for.

### Break 1 (filed as dhaupin/mycelium-sync#10) - vendored `_shared` code edited, no notice

`AGENTS.md`: "Do not edit a vendored file without recording the divergence in `THIRD_PARTY_NOTICES.md` and `DEPLOY.md`."
`THIRD_PARTY_NOTICES.md` marks only `functions/api/health.ts` as `(modified)`; `DEPLOY.md` Pins says
"the three `_shared` modules are copied from that commit".

Against `Gistory` `27125938`, `functions/_shared/sync.ts` and `functions/_shared/guards.ts` differ
(they add a `databaseFromEnv` helper that accepts `MYCELIUM_SYNC` / `MYCELIUM_SYNC_DB`). The other
`_shared` module (`push-fanout.ts`), all four `functions/sync/*.ts`, and both `scripts/db-*.mjs`
are byte-identical to the pin.

Reproduce:

```
git clone https://github.com/dhaupin/Gistory gistory && git -C gistory checkout 27125938
diff -u gistory/functions/_shared/sync.ts   functions/_shared/sync.ts     # DIFFER
diff -u gistory/functions/_shared/guards.ts functions/_shared/guards.ts   # DIFFER
```

### Break 2 (filed as dhaupin/mycelium-sync#11) - `schema.sql` / `migrations` drift, no notice

The pin has `migrations/0014_payment_ledger_append_only.sql` and two `payment_ledger` triggers in
`schema.sql`. This tree has neither. `relay:migrate:check` cannot see it because the parity check
only compares `type IN ('table','index')`, not triggers.

Reproduce:

```
ls gistory/migrations | grep 0014      # 0014_payment_ledger_append_only.sql
ls migrations | grep 0014              # (nothing)
grep -c TRIGGER gistory/schema.sql     # 2
grep -c TRIGGER schema.sql             # 0
```

Consequence: `payment_ledger` is no longer append-only at the database level (SQLite has no
`REVOKE`; upstream enforces it with triggers).

### Break 3 (filed as dhaupin/mycelium-sync#12) - a required check fails on the declared minimum Node

`package.json` `engines.node` is `>=20.19` and `DEPLOY.md` says "Node 20.19 or newer".
`AGENTS.md` requires `npm run relay:migrate:check` to pass. On Node 20.19.0 it exits 1:

```
$ PATH=<node-20.19.0>/bin:$PATH npm run relay:migrate:check
> node scripts/db-migrate.mjs --check
  Gistory migrations -> local D1
  Migration failed: Only URLs with a scheme in: file, data, and node are supported by the default ESM loader. Received protocol 'bun:'
EXIT: 1
```

Cause: `openSqlite()` needs `node:sqlite` (Node >=22.5) and falls back to `bun:sqlite`, which a
plain Node cannot resolve. Fix is either raise `engines.node`/the DEPLOY prerequisite to `>=22.5`
or add a fallback. (CI uses Node 22, so CI stays green and hides this.)

### Break 4 (filed as dhaupin/mycelium-sync#13) - recorded coreforge pin is stale

`THIRD_PARTY_NOTICES.md:34` and `DEPLOY.md:145` both say coreforge `1.10.4`. The tree ships
`1.11.0` (`package.json`, `package-lock.json`, installed, and `.coreforge/stamp.json` all `1.11.0`).
Issue #8 ("adopt 1.11.0") bumped the dependency but not the two pin documents.

```
node -p "require('./package.json').devDependencies.coreforge"   # 1.11.0
node -p "require('coreforge/package.json').version"             # 1.11.0
node -p "require('./.coreforge/stamp.json').coreforge"          # 1.11.0
grep -n '1\.10\.4' THIRD_PARTY_NOTICES.md DEPLOY.md             # :34 and :145
```

### Observed, not filed (latent, currently consistent)

- `migrations/` has three files numbered `0005` (`0005_attachments.sql`, `0005_device_ip.sql`,
  `0005_push_subscriptions.sql`). The runner keys the ledger by `name` (not number) and sorts by
  filename, so today it applies deterministically and parity is green. The numeric prefix no
  longer orders uniquely, which defeats the `NNNN` convention the loader validates; a sixth
  `0005`-style addition or a rename would change apply order silently. Left as a note because it
  is a risk, not a current contradiction.
- `.github/workflows/staging-ff-sync.yml` fast-forwards `staging` to `main` on every push to
  `main`, while `AGENTS.md` says "Work on `staging`; promotion to `main` is a separate decision".
  The two are compatible as documented (staging may run ahead; a non-ff is refused loudly), so
  not a break.

### Method

- Relay pin reconstructed from `dhaupin/Gistory` `27125938` (annotated tag object `63703dec`
  resolves to that commit) and diffed file by file against the vendored set named in
  `THIRD_PARTY_NOTICES.md`.
- Secret sweep over tracked files (UUID / `ghp_` / `github_pat_` / `pa_` / `sk-` / Slack /
  `BEGIN PRIVATE KEY` / long base64 runs) found no credential-shaped strings; the only hits were
  SHA-256 stamps in `.coreforge/stamp.json` and docs placeholders (`GS1-...`).
- `theorums` artifacts: this row, `tasks/log/2026-12-27.md`, and
  `threads/mycelium-db/relay-break-hunt/notes.md`.
