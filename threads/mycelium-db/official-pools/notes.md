# Official pools: the catch-all, without a colony join

## Hypothesis

A user can let their database help a public Mycelium pool without setting up a
colony, choosing a team, or handling a pool credential. The official pools are
shipped work selections; `*` is the catch-all that combines them; a symbiont
runs locally by default. A user who already has a colony, or any colony whose
token they hold, can publish the same receipts with `--publish`.

## Contract

- `mycelium forage pools` lists the official data-only catalog.
- `mycelium forage symbiont --pool '*'` is the default when no foray is named.
- `--pool e8-64,d4-128` selects named pools; `*` combines all of them.
- `--publish` is the explicit choice to use a compute chain. Local is the
  default; `--no-publish` forces local even when credentials exist.
- A pool is not a chain. `mycelium-sync` is the colony; the relay has no pool
  object, scheduler, membership, or write capability.
- Each foray writes under `forays/<foray>/receipts/`; `forage verify` walks the
  whole tree, so a catch-all haul is checked as one artifact.

The catalog is `mycelium/data/pools/official.json` (`mycelium-pools@1`). It
contains four forays and eight units:

| pool | foray | corpus | units |
|---|---|---|---|
| `e8-64` | `mycelium-official-e8-64` | fixed-64 | 2 |
| `d4-64` | `mycelium-official-d4-64` | fixed-64 | 2 |
| `e8-128` | `mycelium-official-e8-128` | fixed-128 | 2 |
| `d4-128` | `mycelium-official-d4-128` | fixed-128 | 2 |

The e8 pools use base 6/7 plus residual 5; the d4 pools use base 6/7 with
residual 0, because `packed-d4` refuses residual bits. The grid is data only;
nothing in the catalog changes a default lane or a release constant.

## Measured

On the pinned checkout, the local catch-all run executed three units across
two forays, verified all three receipts, and published all three to a local
`mycelium-sync` D1 relay:

```text
units=3 published=3 stopped=max_units pool=* errors=[]
verify={"valid": true, "checked": 3, "unsigned": 0}
```

The receipts were signed; the local run above used `--require-signature`. The
receipt is in `receipts/local-relay.json`, without a chain id, token,
passphrase, or signing seed. The local-only path was also exercised with no
token at all, and then across every official unit:

```text
mycelium forage symbiont --pool '*' --out /tmp/pool-local5 \
  --max-units 3 --always --share 100 --no-publish
mycelium forage symbiont --pool '*' --out /tmp/pool-all \
  --max-units 8 --always --share 100 --no-publish
symbiont ran 8 unit(s), 0.9s active, stopped=max_units
forage verify: {"valid": true, "checked": 8, "unsigned": 8, "errors": []}
```

`receipts/local-all.json` records the eight-unit catch-all: all four forays and
all eight units verified with no token, chain, or credential.

## What supports it

1. The catalog is data, so adding a pool does not add an execution surface.
2. `*` is a total selector over the catalog; unknown ids fail closed.
3. The local path never constructs a `GistoryClient`, so there is no pool join,
   token prompt, or relay assumption.
4. The publish path is the existing colony contract: the user names the relay
   and token; the pool only chooses work.
5. Nested verification keeps the catch-all honest: every foray manifest and
   every receipt is rechecked, not just the last one written.

## What would refute it

- any local pool run that requires a token or a membership step;
- a catalog that carries executable code or changes a default lane;
- a `*` selector that omits a pool or accepts an unknown id;
- a receipt published to a chain the user did not name;
- a relay that schedules work or decrypts a receipt;
- a pool credential or chain id leaking into a file, log, or receipt.

## Pins

- mycelium: `627c5415` (catalog and CLI); foray code pin `7bed8d69`
- mycelium-sync: `a32ea69`
- gistory: `aa240ba`
- catalog: `mycelium/data/pools/official.json`, schema `mycelium-pools@1`

The full mycelium suite at this commit is 4,344 passed, 82 skipped; mycelium
`coreforge check` runs 42 gates. The design receipt is checked by
`projects/mycelium_db/design.py`. This is a design note, not a lane proposal;
nothing is submitted and no default lane is changed.
