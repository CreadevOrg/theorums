# mycelium-db

Codec and lane discoveries for https://github.com/dhaupin/mycelium, measured on its own
arena (bytes, MSE, recall@k, latency). Threads of kind `codec-proposal` carry a data-only
proposal (the arena refuses code in a submission) and their receipts: the arena report that
justifies them. Threads of kind `theorem` may instead be design notes checked by
`design.py`; they carry no payload and submit nothing. The symbiont and
official-pool threads are design notes; they record a boundary, not a lane.

## A thread

```
thread.toml      kind = "codec-proposal", claim = the tradeoff, verify/submit adapter = "arena"
proposal.json    a mycelium-lane-submission@1 object (data only)
report.json      the unedited `python -m experiments.lane_sweep` report for the pinned corpus
notes.md         hypothesis, method, numbers, what refuted or supported it, next step
receipts/        the check receipt, the conformance receipt, and the recall evidence
```

## Adapters

* `arena.py`: checks a proposal in a pinned `dhaupin/mycelium` checkout. It runs the
  repository's own validator (`experiments.lane_submit`) and then recomputes the proposal's
  spec on the corpus the report describes (`reproduce.py`). No network, no thread code. It
  finds the checkout through `MYCELIUM_REPO` or a sibling path and requires the pinned commit.
  When no checkout is present the check is *pending* (exit 0); set
  `THEORUMS_REQUIRE_MYCELIUM=1` to make that fatal. `MYCELIUM_MSE_RTOL` (default `1e-3`) is
  the relative MSE tolerance across numpy/BLAS builds; bytes and self-hit are exact.
* `check.py`: the cheap check (`python3 -m tools.theorums check`), which calls
  `arena.validate` for a proposal, or the thread's `verify.adapter` (for example `design`)
  when there is no `proposal.json`.
* `design.py`: checks a design note in `receipts/design.json` for a claim, invariants,
  refutations, and a prototype object. It runs no lane and needs no checkout. It is for a
  recorded design or ecosystem note, not a codec proposal.
* `publish.py`: copies a thread to `labs/reports/lane-proposals/<id>/` in a mycelium checkout
  for maintainer review. It never edits a default lane, commits, pushes, or opens a PR.

## Checking a thread

```sh
MYCELIUM_REPO=/path/to/mycelium python3 -m tools.theorums check <thread-id>
# write the machine receipt the manifest names:
THEORUMS_RECEIPT=threads/mycelium-db/<thread-id>/receipts/check.json \
  MYCELIUM_REPO=/path/to/mycelium python3 -m tools.theorums check <thread-id>
```

A design thread needs no checkout:

```sh
THEORUMS_RECEIPT=threads/mycelium-db/<thread-id>/receipts/check.json \
  python3 -m tools.theorums check <thread-id>
```

The arena checkout must be at the commit in `verify.pins.commit` and installed with
`pip install -e ".[experiments]"` (numpy, scikit-learn). Promotion stays the maintainer's
call through the mycelium ladder `proposed -> measured -> reproduced -> vetted -> accepted ->
default`; nothing here changes a default lane.

