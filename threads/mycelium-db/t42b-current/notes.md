# T42b on current staging: the warm baseline, and +0.54 not +0.60

## Question

Does the committed baseline and the T42b claim reproduce on the current staging
checkout? T42b says `e8.v1.d64.b8.q7.r5` (7+5) gains **+0.60 recall@10 points**
over the default `e8.v1.d64.b8.q6.r5` (6+5) for **+8 B/code** on sklearn
digits, 1,197 fit / 600 queries, seeds 7/11/23. This is the warm-up: it says
what a real effect looks like before a new candidate is believed.

## Hypothesis (written before the run)

*The baseline sweep and the T42b delta reproduce within build noise on the
current staging commit; +0.60 is a single-build point estimate, not an exact
constant.*

What would refute it: a different corpus hash, a different Pareto lane set, a
failed lane, or a recall delta of the wrong sign or a different order of
magnitude.

## Method

Pinned: `dhaupin/mycelium` at the commit in `thread.toml` (code 0.5.0, harness
1), numpy 2.5.5, scikit-learn 1.10.0. No network.

```sh
python -m experiments.lane_sweep --force --out report.json
python -m experiments.lane_second_corpus
python -m experiments.lane_node_conformance
python receipts/conformance.py --kernel e8 --dim 64 --base 7 --residual 5 \
  --mycelium <checkout> --out receipts/conformance.json
```

`report.json` is the unedited `lane_sweep` output; the T42b digits report is
`receipts/second_corpus.json`; the Node snapshot check is
`receipts/node_conformance.json`; the stronger encode/decode byte-identity check
is `receipts/conformance.json`. `lane_sweep` writes fixed paths under
`labs/data`, so restore the checkout afterwards; the thread keeps its copies.

## Numbers

Baseline (`lane_sweep --force`, 64D, 128 samples, 8 clusters, seed 33, corpus
`e2c290ba…`): **56 candidates, 56 passed, 0 failed, 15 Pareto lanes**, best
bytes 16 B, best MSE 7e-08. That is the same Pareto set as the committed table.

T42b (`lane_second_corpus`, digits `fccc407a…` for seed 7, 168/168 lane
evaluations passed):

| lane | bytes | mean MSE | mean recall@10 |
| --- | ---: | ---: | ---: |
| 6+5 (default) | 93 | 0.01125298 | 0.990167 |
| 7+5 (candidate) | 101 | 0.00264390 | 0.995611 |
| delta | +8 | −0.00860908 | **+0.544 pts** |

Per-seed recall delta: seed 7 +0.517, seed 11 +0.533, seed 23 +0.583 points.
The MSE reproduces exactly to eight decimals; only recall moves, because a
different numpy build changes a few quantization ties and therefore a few
top-10 sets.

Node conformance: the 7+5 snapshot carries `code_nbytes = 101` on both sides,
Node returns the same top-1 (`node-000`), and the stronger re-encode check
reports identical code bytes and exact decoded float64 vectors (max abs diff
0.0).
The conformance was re-run on the pinned checkout: `mycelium-lane-node-conformance@1`
reports `code_nbytes = 101` and `node_top_matches: true`.

## What supports and what refutes

Supports: the harness is warm and deterministic on the current checkout; a
+0.5-point recall effect for +8 B is the real scale here; 7+5 is genuinely
more accurate than 6+5 on digits.

Refutes: that +0.60 is a reproducible constant. The reproduced mean on this
stack is **+0.544**. A maintainer should read T42b as "≈ +0.5 to +0.6 points",
not +0.60 exactly.

This thread is a reproduction, not a new promotion claim. 7+5 is off the
MSE Pareto front at 101 B (6+6 has lower MSE at the same bytes); the candidate
space is covered by `residual-knee-56` and `residual-knee-128`.

## Second-checkout reproduction

A detached worktree at the same pin (`/tmp/mycelium-second`) re-ran
`lane_sweep --force`: same corpus hash, 56/56 passed, the same 15 Pareto lane
ids, and identical MSE to the last digit. `arena` also re-verified the 7+5
proposal there (`101 B / MSE 2.096e-05`), so the report is not tied to one
working tree.

The arena receipt from that worktree is `receipts/check_second_checkout.json`.

## Pins

- mycelium: see `verify.pins.commit`; code 0.5.0, harness 1
- baseline corpus: `e2c290ba…` (synthetic-64, 128 samples, seed 33)
- digits corpus: `fccc407a…` (seed 7; seeds 11/23 in the receipt)
- numpy 2.5.5, scikit-learn 1.10.0
