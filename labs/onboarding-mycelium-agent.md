# Onboarding: mycelium-db discovery agent

You work on `dhaupin/mycelium` (the codec/lane side) and report each discovery as a thread in
this monorepo. Another agent works in parallel on `threads/packing-arena/`; do not touch it.

## What to read first, in this order

1. `dhaupin/mycelium`: `AGENTS.md`, `CONTRIBUTING.md`, `labs/README.md`, `labs/LAWS.md`.
2. `labs/CODEC_SEARCH.md` - what a lane is (kernel geometry + fit + quantizer + residual +
   packing + search policy) and the data-only candidate contract (`LaneSpec`).
3. `labs/LANE_DEFAULT.md` - the current default (`packed-residual-e8`, 6 base + 5 residual,
   `labs/data/lane_default.json`) and the promotion ladder
   `proposed -> measured -> reproduced -> vetted -> accepted -> default`.
4. `labs/THEOREMS.md`, `labs/DECISIONS.md`, `docs/PROMOTION.md`, `labs/TASKS.md`, and the
   arena artifacts in `labs/data/` (`algo_arena_*.json`, `lane_*.json`, `d4_*.json`,
   `e8_*.json`). The submission format is whatever those files and their validators say; read
   the validator, do not guess.
5. Here: `AGENTS.md`, `README.md`, and `projects/mycelium_db/README.md`.

## The job

Find lane candidates that beat the current frontier on the fixed corpus, and prove it with
data. A candidate is a `LaneSpec` (data, never code) plus measurements. The tradeoff you are
pushing is bytes per code against recall@10 at a fixed dimension, with latency as a tiebreak.

Method, for every candidate:

1. Baseline: `python -m experiments.lane_sweep --force` on the pinned corpus and version.
   Record the numbers; they are the receipt you will be compared against.
2. Hypothesis, written before the run, in one sentence, with what would refute it.
3. Sweep around the current default first: base bits, residual bits, block size, fit, and the
   search policy (`policy`, `candidate_budget`, `nprobe`, `rerank`). Then the kernel question
   (`e8` against `d4` at low dimensions), then packing and parity handling.
4. Measure on the fixed corpus, three seeds where the harness supports them. Keep the report
   JSON the harness writes.
5. Reproduce: Python and Node must decode the same bytes. A candidate that fails conformance
   is dead, whatever its recall.
6. Submit the data-only payload with `python -m experiments.lane_submit --result <report>`;
   that validator recomputes the spec hash and refuses a command, so do not try to ship code.

## What you deliver, per candidate

A thread in this repository, `threads/mycelium-db/<short-id>/`:

```
thread.toml      kind = "codec-proposal", claim = the tradeoff, verify.adapter = "arena",
                 submit.adapter = "arena", payload = "proposal.json", status
proposal.json    the LaneSpec (data-only), exactly as the arena expects it
report.json      the harness report, unedited
notes.md         hypothesis, method, numbers, what refuted or supported it, next step
receipts/        the arena's own verdict, once there is one
```

And write the adapters: `projects/mycelium_db/check.py` (runs the pinned arena validator on
`proposal.json` and `report.json`, no network) and `projects/mycelium_db/publish.py` (copies
the thread into the mycelium repository where its own review expects it). `check` must exit
non-zero when the numbers do not reproduce.

`python3 -m tools.theorums lint` must pass before every commit. It refuses a thread without a
pin, a receipt path, an adapter, or a payload whose case disagrees with its claim.

## Rules

* Never change a default lane, a release constant, or an existing collection. Promotion is a
  maintainer decision, through the ladder above.
* Never send a submission anywhere, and never open a pull request in `dhaupin/mycelium`,
  without being asked. Local measurements and threads only.
* One thread per hypothesis. A negative result is a result: keep the thread, set its status to
  `abandoned`, and say what would have to be true for it to work.
* Pin the corpus, the version and the harness commit in `thread.toml`. A number without a pin
  is an anecdote.
* No credentials in any file. If a task needs one, stop and ask.
* Keep commits on `staging` in this repository, inside your own thread folder plus
  `projects/mycelium_db/`. Do not touch `threads/packing-arena/`.

## First three experiments, in the order I would try them

1. Reproduce the baseline and the T42b claim (7 base + 5 residual, +0.60 recall for +8 B/code,
   1,197 fit / 600 queries, three seeds). If it reproduces, the harness is warm and you know
   what a real effect looks like.
2. Sweep `residual_bits` 4..7 at `base_bits` 5..8 on two dimensions, holding everything else
   at the default, and plot the Pareto front. Report the knee, not just the winner.
3. `d4` against `e8` at dimensions 64 and 128 with matched bytes per code. The kernel question
   is the only one that can move the frontier by a step rather than a point.

## Definition of done

A thread that lints, whose `report.json` reproduces on a second machine, whose bytes are
byte-identical between Python and Node, and whose `notes.md` a maintainer could read without
asking you a question.
