# Forage: a colony of Python foragers over a Gistory chain

Status: the protocol is implemented and the relay is built; the production Pages/D1
deployment is the remaining step. No submission. The client is `mycelium forage`
(P1/P1b); the self-hosted relay is `dhaupin/mycelium-sync` (P0).

## The idea

A forager runs one pinned foray on one device. A colony is a group of hyphae sharing a chain. A
foray is a corpus + grid + budget; a shard is one unit of work; a receipt is the signed, data-only
result. The metaphor is right: a foray can come back with a haul (a new Pareto point) or barren (a
negative result), and both are worth recording.

## Vocabulary

| word | meaning |
| --- | --- |
| forager | the Python client, `mycelium forage` |
| hypha | one connected device |
| colony | a pool of devices sharing a Gistory chain |
| foray | one campaign: corpus + grid + budget + pins |
| shard | one content-addressed unit (one grid point, or a small batch) |
| receipt | a signed data-only result for a shard |
| haul | a shard or set that moves the frontier |
| barren | a shard that reproduced nothing new; still a result |

## Foray manifest

```json
{
  "schema": "mycelium-foray@1",
  "foray": "residual-knee-128-lg",
  "project": "mycelium-db",
  "corpus": { "profile": "fixed-128-lg", "hash": "74acfcd3..." },
  "pins": { "code": "fa5e7dc7", "code_version": "0.4.0", "harness": "1" },
  "grid": {
    "kernel": ["e8", "d4"], "dim": [64, 128],
    "base_bits": [5, 6, 7, 8], "residual_bits": [2, 3, 4, 5, 6, 7, 8],
    "block": [8], "fit": ["per-block-center-scale"], "search": ["flat"]
  },
  "verify": { "replicas": 2, "spot_check": 0.1 }
}
```

A shard id is `sha256(canonical(unit))`, and the unit includes the corpus hash, the code and harness
pins, and the whole grid point. A forager that cannot reproduce the pins refuses the foray.

## Records in the colony chain

```
devices       {id, name, lastSeen, currentShard}
delegations   {device, colony, scope, expires, sig}
forays        {id, version, manifest, owner}
claims        {shard, device, issued, expires, prio}
receipts      {id, shard, spec, corpus, pins, metrics, device, wallMs, sig}
summaries     {generatedAt, counters, frontier}
```

Merge rules, ours rather than Gistory's prompt-shaped merge:

- **receipts**: union by id; if two receipts for one shard disagree, the one that recomputes wins.
  A receipt is data only. It never carries a command, a path, or a credential.
- **claims**: LWW by expiry, then device id. Expired claims free the shard. Concurrent claims are
  allowed; the deterministic priority `sha256(device || shard)` decides who backs off.
- **devices**, **delegations**, **forays**, **summaries**: LWW by their natural clock.
- Clock skew shifts a claim winner. That wastes work; it cannot produce a wrong result.

## Why no coordinator in v0

Gistory is a blind relay with sequence numbers and LWW payloads, not a lease server. The cheap
version is at-least-once work:

1. Pull the colony chain, take unclaimed shards by priority.
2. Push a claim with a TTL, re-pull, confirm no higher-priority live claim exists.
3. Run the shard, push a signed receipt.
4. A verifier recomputes a sample and all frontier-changing receipts, and records pass or a named
   mismatch.

Duplicate shards cost compute, not correctness. A coordinator is a later optimisation, triggered by
a measured duplicate rate, not assumed.

## Gistory mapping and the Python client

The relay model is generic even though the app merge is not. Pinned at `ea08fbd`:

- `passphrase + chainId -> PBKDF2(100000, SHA-256) -> AES-GCM-256`
- payload `base64(iv) + "." + base64(ciphertext)`; plaintext tagged `0x01` JSON or `0x02`
  deflate-raw
- `POST /sync/handshake`, `POST /sync/push`, `GET /sync/pull`, `GET /sync/status`
- pairing token `GS1-<chainId>.<writeSecret>`; the relay stores only `SHA-256(writeSecret)`

The Python transport is implemented in `mycelium/gistory.py` (`GistoryClient`,
`hashlib.pbkdf2_hmac`, `cryptography` AESGCM, `zlib` raw deflate, `urllib`). No Node
and no npm are needed for the forager. The browser page can use `gistory-sync`
1.2.0; the client and the relay both pin the same protocol.

## Implementation (2026-12-26)

- **P1** (mycelium #270, `9814c70f`): `mycelium.gistory` + `mycelium.colony`; the
  `forage join/status/publish` commands.
- **P1b** (mycelium #271, `56f81038`): Ed25519 receipt signatures via
  `MYCELIUM_FORAGE_KEY`, `--require-signature`, and shard claims with expiry.
- **P0 relay** (mycelium-sync #1, `d3f87fa9`): `mycelium-sync.creadev.org` is a
  coreforge 1.10.4 site with Gistory `v1.2.0` (`27125938`) sync routes only:
  handshake, push, pull, status, the shared sync/guards/fan-out modules, D1
  migrations, schema, migration and maintenance runners. `api/health.ts` is the
  only local fork (`mycelium-sync-relay`; no secrets/object-storage capability).
- **Relay client** (mycelium #273, `e9e44d8b`): `MYCELIUM_FORAGE_RELAY` overrides
  the default relay; `--relay` still wins. `join/status` now read Gistory's
  `serverSeq` and `devices`, not the fake relay's `head`/`roster`.
- **Upstream ask** (Gistory #136): transport-only Python client + shared
  conformance vectors. Issue, not a PR, because another agent is working there.

Local evidence (2026-12-26, `mycelium-sync` main `7817ffe`):

- `coreforge doctor`: 47 gates, 0 fail; `npm run build`: 5/5 pages, including a
  clean build after removing `web/node_modules` (`prebuild` installs them).
- `tsc -p tsconfig.json` and `wrangler pages functions build`: pass.
- `relay:migrate:local`: 15 migrations applied; `relay:migrate:check`: `schema.sql`
  matches the migration-built shape.
- `GET /api/health`: `ok:true`, `service:mycelium-sync-relay`, `sync:true`.
- Two clients handshake, push, pull, decrypt; `forage join`/`forage status` work
  against the local relay. Status sees two devices and head `1`.

Live (2026-12-26, `mycelium-sync.creadev.org`): the Pages deploy serves the site
and `functions/` (root at `web`; the web prebuild copies the functions into
`web/functions`). `GET /api/health` answers 503 with
the production D1 had no schema. The Migrate D1 workflow now mirrors Gistory's
lane (manual dispatch, dry run default; a main push touching `migrations/`).
With the `production` secrets in place it ran the 15 migrations, re-checked
schema parity, and `/api/health` now returns 200 with `capabilities.sync:true`.

The live two-device smoke (`smoke-5d0c66355abd`) handshook, pushed one encrypted
record, pulled it from the second device, and read a two-device roster. The first
Python attempt was refused by Cloudflare with 1010; the client now sends a real
`User-Agent`, and mycelium PR #274 (`a8e838bd`) is merged.

The companion Maintain D1 lane is now in `mycelium-sync` (`7817ffe`): daily at
03:17 UTC, manual dry run by default, with the same `verify` gate and the
maintenance SQL self-check. A dry run against production passed. Gistory has
open issues #137 (normalize pasted Cloudflare ids in both workflows) and #138
(decide whether migrations, schema, and the DB runners ship in the release
tarball, which currently includes `DEPLOY.md` but not those files).

## Relay decision

Use one subdomain, `mycelium-sync.creadev.org`. Cloudflare's free tier does not
allow a second-level subdomain, so the relay is not `sync.mycelium.creadev.org`.
The relay is a Cloudflare Pages project: build `npm run build`, output
`web/dist`, functions at the repo root `functions/`, one D1 database bound as
`GISTRY_DB`. The site shell is coreforge; the relay code stays upstream-shaped
so Gistory's own coreforge migration has a working reference.

Not done yet: create the production D1, bind it in Pages, attach the custom
domain, and run a remote two-device `live-test-*` smoke. These need Cloudflare
credentials and are deliberately outside this thread.

## Website

`mycelium.creadev.org/network`:

- authenticated colony view: roster, current shard per device, units/hour, failures, foray
  progress, frontier
- create a colony, show a `GS1` token/QR, hyphae join, owner pause/resume
- public view: counters and frontier only, never receipts or device names

The public view needs a deliberately public summary; it cannot be a decrypt of the private chain.

Decision: build both — the authenticated colony view for owners and members, and a public
aggregate board (counters and frontier only).

## Security

- no submitted code; a shard is a LaneSpec and a corpus hash
- receipts signed with a per-device Ed25519 key; the colony verifies before merging
- unknown code/harness/corpus pins are refused
- resource caps on the forager (`--max-minutes`, `--max-shards`, `--threads`), no network except
  the relay
- pairing token and passphrase live in the keyring or environment, never in a file
- sybil resistance: colony invites, device caps, redundant receipts, reputation

## Scaling caveat

The relay caps a blob at 5 MB and a push carries the whole colony payload. Tens of devices are
fine; hundreds need per-foray chains, per-device receipt shards, or a retention window with
summaries. That is a storage change, not a protocol rewrite.

## Phases

Decision: P0 first. The local run and verify are cheap, testable without a relay, and fix the receipt
format the chain will carry. P1 follows once the receipt is stable.

1. **P0, local**: `mycelium forage run foray.json` and `forage verify`; receipts on disk.
2. **P1, chain**: Python Gistory port, `forage join GS1-...`, `forage status`; claims and receipts.
3. **P2, web**: `/network`, colony creation, invite QR, pool aggregate.
4. **P3, scale**: coordinator leases, redundant verification, public board, reputation.

## What would refute it

- A duplicate-claim rate that makes redundant verification cost more than a coordinator.
- A receipt set that cannot fit the relay cap after sharding and retention.
- A forged receipt that passes recomputation, or a merge that lets two devices disagree.
- A pairing token or passphrase leaking into a file, a log, or a public page.

None of those is measured yet; this is a design, not a result.

## Open questions

1. Relay origin: `gistory.creadev.org/sync` or a mycelium-hosted relay?
2. Pin the published `gistory-sync` version when it lands; until then `ea08fbd`.
3. Public board: separate chain with a published key, or counters in the private chain plus a
   static summary endpoint?
4. Default shard size: one grid point (fine-grained, chatty) or a 56-lane batch (fewer claims)?
5. Coordinator trigger: what duplicate rate justifies it?

## P0 landed

`mycelium forage run foray.json --out receipts/` and `mycelium forage verify receipts/` are in
mycelium PR #269, squash-merged as `fd4690bf`. P0 is local: a grid of pinned lane specs, one
content-addressed receipt per unit, no chain, no signature, no network. A foray whose corpus hash
does not match the profile is refused, and a tampered receipt fails verification.

The next step is P1: the Python Gistory port and `forage join GS1-...`, so these receipts can
travel in a colony chain.

## P1 landed

`mycelium.gistory` is the pinned transport in Python: PBKDF2, AES-GCM, the
`0x01`/`0x02` payload tags, handshake/push/pull/status, and `GS1` tokens.
`mycelium.colony` carries `mycelium-colony@1` with the merge rules above.
`mycelium forage join|status|publish` use them; the token and passphrase are
read from environment variables and never written to disk. Landed in mycelium
PR #270 as `9814c70f`.

Still open: receipts are unsigned, the forager does not write claims yet, and
there is no `/network` page. Next is signing and claims, then the two boards.

## P1b landed

Receipts now carry an Ed25519 signature over their content hash, and a
forager claims free shards by `sha256(device:shard)` priority with an
expiring lease; `run --shard` runs only the claimed units. Verification
recomputes every receipt and checks the signature when present;
`--require-signature` refuses an unsigned one. Landed in mycelium PR #271 as
`56f81038`.

`gistory-sync` 1.2.0 is published on npm; the browser boards pin it. The
Python client still speaks the protocol pinned at `ea08fbd`. The live relay at
`gistory.creadev.org` reports `sync: true`; the client tests run against an
in-process relay, not the live chain, so a live join is the next smoke test.

Still open: `/network` (authenticated colony and public aggregate), and the
claim/backoff loop is deliberately simple until a duplicate rate is measured.


## Coreforge 1.11 adoption (2026-12-27)

The relay and the client moved to the Coreforge 1.11.0 release (`coreforge` main
`97251a57`, tag `v1.11.0`; npm 1.11.0). The relay PR is
[dhaupin/mycelium-sync#8](https://github.com/dhaupin/mycelium-sync/pull/8),
merged as `d4c96de5`; the client PR is
[dhaupin/mycelium#285](https://github.com/dhaupin/mycelium/pull/285),
merged as `9e21db50`. Gistory main is `eda251d` (`1.2.0` plus the Coreforge
cutover); its `coreforge` pin is `1.11.0` and `coreforge update --check` is
clean.

Relay checks on the merged tree: `coreforge check` 39 gates, `build:verify`
6/6 pages (HEAD, SHIPPED, PERF), `doctor` 0 fail. Client checks: `coreforge
check` 42 gates, `build:verify` 29/29 pages, `update --check` up to date,
`doctor` 0 fail. Live relay `GET /api/health` returned `ok:true`, D1
`Query completed`, `sync:true` after the main fast-forward.

The relay is still vendored from Gistory `v1.2.0` / `27125938`; only
`api/health.ts` is a local fork. No credential or database id is recorded in
this thread.

Gistory closed #137 and #138 at `eda251d`: both D1 lanes call
`scripts/normalize-cloudflare-secrets.mjs --verify`, and `npm pack --dry-run`
includes `migrations/`, `schema.sql`, `scripts/db-migrate.mjs`, and
`scripts/db-maintain.mjs`. Issue #136 (transport-only Python client and shared
conformance vectors) remains open.

## Re-test and coverage review (2026-12-27)

The core path is exercised end to end. Unit coverage: `tests/test_forage.py`,
`tests/test_colony.py`, and `tests/test_gistory.py` are 22 passing tests. The
profile guard is separate but was checked before the codec run: all ten
registered hashes match.

Live relay re-test at `mycelium` `d26c93cc` (PR #287 head), `mycelium-sync`
`d4c96de5`, Gistory `eda251d`, Coreforge `1.11.0`:

- Two devices joined the same `smoke-*` chain; the status view saw both.
- Each device claimed one shard; the claims were different.
- Device A ran only its claimed shard, signed the receipt, and
  `forage verify --require-signature` passed.
- `forage publish <foray-root>` pushed one receipt; device B's status saw one
  receipt and two claims.

The first live publish failed: `forage publish <root>` globbed
`<root>/*.json`, picked up the foray manifest at `<root>/foray.json`, and
reported `receipt hash does not match its body`. `load_receipts` now selects
`<root>/receipts/` when present and requires the receipt schema; passing the
receipts directory still works. Regression tests cover both the loader and the
CLI publish path. Fixed in `dhaupin/mycelium#287`.

Coverage that is still deliberately open:

- `/network`: the authenticated colony view and the public aggregate board are
  specified but not built.
- A repeated claim on one device is now idempotent: the CLI pulls a stable
  observer identity that includes its own live lease, and the live test claimed
  two different shards on consecutive calls. The duplicate-claim **rate**
  across concurrent devices and the coordinator trigger remain unmeasured.
- The relay cap, retention window, and large-colony behaviour are not tested at
  scale.
- The live checks are smoke tests, not a soak or a forged-receipt test.

The Python pairing-token parser also now accepts the browser's
case-insensitive `GS1-` prefix; the earlier case-sensitive parser rejected
`gs1-...` only on the Python side. Both fixes are in `dhaupin/mycelium#287`.

The smoke is recorded in `receipts/live-2026-12-27.json`; it contains no token,
passphrase, signing key, or ciphertext.

## Gistory #136

The maintainer direction changed after the original ask: Gistory ships both sync dialects in one repository. There is no sibling `gistory-python` package and no second vector copy.

Gistory `main` now carries the shared corpus and the browser runner from
[#142](https://github.com/dhaupin/gistory/pull/142), merged as `1b6a454`
(`tests/vectors/`, `bun run sync:vectors`). The owner's corpus keeps the relay
envelope (`blobs[{seq, deviceId, data, createdAt}], serverSeq`) separate from
the Python wrapper and records the watermark invariant in the vector README.

[Gistory #141](https://github.com/dhaupin/gistory/pull/141) was rebased onto
`1b6a454` and now adds the Python dialect under `python/` rather than a sibling
repository:

- `python/gistory_sync`: token parsing, PBKDF2/AES-GCM payloads, and
  `handshake`/`push`/`pull`/`status`;
- `python/tests/test_vectors.py`: reads the landed corpus directly and dispatches
  all 34 cases (token, crypto, payload, relay, unknown fields);
- `python/tests/test_client.py`: watermark advance/stop, own-row exclusion,
  `include_self`, and pagination;
- a pinned Python 3.10/3.12 CI job, `docs/python.md`, and a root README section.

Local evidence: 13 pytest tests pass, covering all 34 shared cases; the secretless
handshake/status paths omit the write secret instead of sending an empty header
value; PR #141 is open and mergeable, and both `python` checks are green. The
Python distribution is not published to PyPI; users install `./python` from the
checkout. No submission was made.
