# Local views close the work loop

## Question

The official pools let a user contribute locally, and the colony lets a group
share receipts. Neither surface answers the everyday questions: *what have I
done, how far through a pool am I, and who is in this colony?* Before this
change the answers were a pile of JSON files and `forage status` counts. This
thread records the read-only management layer that closes that loop.

## Hypothesis (written before the change)

*A small set of read-only views is enough: `forage work` groups local receipts,
`forage pools --dir` shows per-pool completion, and `forage devices` shows the
colony roster. The work and pool views can be completely local; the device view
needs the chain the caller already pulled and decrypted. The site can mirror the
shipped catalog without becoming a second source of truth.*

What would refute it: a view that writes the chain or uploads a receipt, a
local view that demands a token, a pool table that omits a catalog pool or
double-counts a shard, a static catalog that drifts, or a device view that
claims an access-control power the chain does not have.

## Contract

- `mycelium forage work [DIR]` reads `DIR` (default `haul`), loads every
  receipt, verifies each receipt's own hash, and groups rows by foray and
  official pool. It prints receipts, signed/unsigned counts, distinct shards,
  and lanes. It never contacts a relay.
- `mycelium forage pools --dir DIR` keeps the shipped catalog and adds local
  progress: distinct shards done, receipts, and signed receipts per pool. The
  denominator comes from `expand_units` on the pinned foray, not a hand count.
- `mycelium forage devices` pulls and decrypts the colony with the existing
  client, then prints name, device id, last-seen time, current shard, claims,
  and receipts. It marks this device. It is a roster view, not an authority.
- The site has `/pools`, generated from `web/public/data/pools.json`. The page
  fetches only that file; it does not upload a receipt or ask for a token.

Every view returns `schema: "mycelium-cli@1"` with `--json`. The payload schemas
are `mycelium-work@1`, `mycelium-pools@1`, and `mycelium-devices@1`.

## Method and evidence

Pinned: `dhaupin/mycelium` at the commit in `thread.toml`, mycelium-sync
`a32ea69`, gistory `40faa88`. No network is used by the work or pool view; the
device view was exercised against a local `wrangler` D1 relay.

```sh
mycelium forage symbiont --pool e8-64 --out /tmp/view-device-haul \
  --max-units 1 --always --share 100 --no-publish
mycelium forage work /tmp/view-device-haul
mycelium forage pools --dir /tmp/view-device-haul
```

The local run produced one e8-64 receipt at 93 B. `work` reported one receipt,
one distinct shard, and lane `e8.v1.d64.b8.q6.r5`; `pools --dir` reported
`1/8` units done and `e8-64` at `1/2`. The test suite pins those shapes in
`tests/test_pools.py`.

For the device view, a fresh chain was created on a local relay, joined as
`laptop`, and one receipt was published with the matching device id. The view
reported one device, `receipts 1`, `claims 0`, and marked this device. The test
run used a local D1 database; no chain id, token, passphrase, or signing seed
is stored in this thread.

The site data is a byte-for-byte copy of the shipped catalog:

```text
sha256  mycelium/data/pools/official.json
sha256  web/public/data/pools.json       (equal)
d5ef3d4a01fe9a69f882201f84b74dae8f053b3f9b3bf44098b8b8d4ed2c658a
```

`npm run build` rendered 29/29 routes; the SEO audit reported 0 failures. A
unit test (`test_site_pool_data_matches_the_catalog`) fails if the two catalogs
drift.

## What supports it

1. The work and pool views are pure functions over local files; they cannot
   write a chain.
2. Distinct-shard counting makes a repeated receipt visible as a duplicate
   rather than inflating progress.
3. The pool denominator is derived from the same foray grid the runner uses,
   so a catalog change moves the view and the work together.
4. The device view reuses the colony's existing pull and merge; it adds no
   write, no token, and no relay role.
5. The static page reads the shipped catalog, so the site cannot become a
   second source of truth without a test failing.

## What would refute it

- `forage work` or `pools --dir` making a network call or needing a credential;
- a progress count that counts the same shard twice;
- a pool table that omits a catalog pool or invents a unit;
- `forage devices` writing the chain, or implying it can revoke a device (it
  cannot: write access is chain-wide and the roster is advisory);
- a site catalog that differs from `mycelium/data/pools/official.json`;
- a default-lane, release-constant, or collection change hidden in a view.

## Limits and next step

- `work` verifies a receipt's own hash, not the measurement. Use
  `forage verify` for a full recomputation.
- The device view shows the roster; it does not implement membership or
  revocation. Losing the chain credentials is the leave mechanism.
- A future UI can read the same JSON. It must not become a second write path.
- A browser-side receipt viewer is deliberately not shipped: reading a user's
  local `haul` from a public site would be a new data path, not a view.

## Delivery

The pools catalog shipped in `dhaupin/mycelium#289`; the views and `/pools`
page shipped in `#290`, both on `staging`. This thread is a design record, not
a promotion: no default lane or release constant moved.

## Pins

- mycelium: see `verify.pins.mycelium` (views, CLI, tests, site page)
- mycelium-sync: `a32ea69` (local relay for the device-view smoke)
- gistory: `40faa88` (merged docs; transport contract unchanged)
- catalog: `mycelium/data/pools/official.json`, mirrored at
  `web/public/data/pools.json`
- schemas: `mycelium-work@1`, `mycelium-pools@1`, `mycelium-devices@1`
