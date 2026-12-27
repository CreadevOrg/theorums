# Symbiont mode: opt-in idle-cycle foraging

Status: design and implementation recorded; the opt-in hypothesis is not yet
measured on real users. No submission and no token.

## The question

Can a Mycelium user lend a bounded sliver of idle compute to a pinned public
foray, keep the result on a chain they control, and improve the shared lane
frontier without turning the database into a telemetry client?

The inversion is the point. Telemetry sends observations about the user to the
vendor. A symbiont sends work about a public corpus to a shared result pool.
The only thing that leaves the machine is a signed receipt bound to a pinned
foray: no collection names, queries, vectors, passphrases, or usage history.

## What was implemented

Pinned at `dhaupin/mycelium` `9b8c5759`:

- `mycelium/gistory.py` is now a policy wrapper over the published
  `gistory-sync>=1.3.0` package. Gistory owns pairing tokens, PBKDF2, AES-GCM
  framing, and the relay routes; Mycelium owns `MYCELIUM_FORAGE_RELAY`, bounded
  429/503 retries, and the observer identity used to read its own writes.
- `mycelium/symbiont.py` and `mycelium forage symbiont` add the opt-in loop:
  `--share` duty cycle, `--max-minutes` active cap, `--max-units`, idle gating,
  `--once`, `--no-publish`, signing, and a separate symbiont device identity.
- The default compute-chain variables are `MYCELIUM_SYMBIONT_TOKEN`,
  `MYCELIUM_SYMBIONT_PASSPHRASE`, and `MYCELIUM_SYMBIONT_KEY`. The command does
  not start by import or page load; the explicit invocation is the consent act.
- `search` is now a `mycelium-foray@1` grid axis, so a foray can compare
  registered search policies without executing submitted code.
- `forage verify` binds a receipt to its unit, spec, foray, corpus, pins, and
  shard; it requires every deterministic metric and rejects a rehashed receipt
  whose metadata or metrics do not reproduce. The same validation is used by
  `forage publish`, `colony.load_receipts`, and remote colony merges.
- `MYCELIUM_CODE_PIN` or `MYCELIUM_GIT_COMMIT`, when set, must match the
  foray's `pins.code`.

The transport and relay records are at `dhaupin/mycelium-sync` `9c00bee`
(operator docs, separate compute chain) and `dhaupin/gistory` `6111122` (the
Gistory-side boundary). `gistory-sync` 1.3.0 is the published Python package;
no Rust dialect was added.

## Method and local evidence

A local smoke test on `fixed-64`, one e8 6+5 unit, with `--no-publish --once
--always` produced one verified receipt and the expected `mycelium-symbiont@1`
report. The targeted Python battery covers the binding failures:

- a rehashed receipt with a changed `spec` is rejected;
- empty metrics and changed pins are rejected;
- a receipt republished under another foray is rejected;
- `search: ["flat", "exact"]` expands to two units with different shard ids;
- a code-pin mismatch is refused;
- the symbiont claims, runs, verifies, and publishes against a fake transport;
- `--no-publish` runs locally without a chain.

The full `mycelium` Python suite passes in the pinned worktree: 4,336 passed,
82 skipped. The design receipt is checked by `projects/mycelium_db/design.py`;
this is a design check, not a measured opt-in result. `mycelium-sync` runs 39
coreforge gates and its relay typecheck/function build clean, and Gistory's
`check-docs` passes over the new boundary page.

## What supports the idea

The existing pieces compose without a new service:

1. Gistory already provides the encrypted chain and relay contract.
2. Mycelium already provides pinned forays, LaneSpecs, shard ids, receipts,
   and the promotion ladder.
3. A separate compute chain gives least privilege and keeps receipt traffic out
   of the user's primary data chain.
4. The fixed corpus means the work is public and the result is checkable.
5. A maintainer can recompute a frontier-changing receipt; peers can spot-check
   a sample. The relay never needs to see plaintext.

## What would refute it

This is a hypothesis, not a promise. It is refuted by any of:

- an opt-in rate too low to improve the default lane;
- duplicate claims costing more compute than a coordinator would save;
- the receipt set or full-state snapshots outgrowing the relay budget;
- a forged or unbound receipt passing verification;
- a consent default that runs without an explicit start or cannot be stopped;
- energy, thermal, or visible user cost exceeding the measured benefit;
- a leak of the token, passphrase, signing seed, or user collection.

If those happen, the correct record is a negative result with the measured
numbers, not a relaunch under a friendlier name.

## Limits and next measurements

- The published `mycelium-db` wheel predates this work; a new release is needed
  before `pip install "mycelium-db[forage]"` carries the symbiont and the
  Gistory dependency.
- The loop is a duty-cycle approximation. It does not yet account for energy,
  thermal state, battery, or metered networks.
- Duplicate claims remain allowed; the priority/backoff protocol is not yet
  tightened. The cost is wasted work, not a wrong result.
- Full-state snapshots mean a long compute chain grows quickly. Use one chain
  per foray and bound the receipt set.
- The next useful measurement is a small opt-in cohort on a fixed foray:
  minutes contributed, duplicate-claim rate, receipts verified, and whether any
  lane crosses the frontier. A zero-improvement run is a valid result.

## Pins

- `gistory-sync` 1.3.0 (PyPI)
- Gistory docs/boundary: `6111122`; base `fa0bbeb`
- shared protocol vectors: `1b6a454`
- Mycelium: `9b8c5759`
- mycelium-sync: `9c00bee`
- relay: `https://mycelium-sync.creadev.org`
