# T42b reproduction: the harness is warm, and +0.60 is really +0.54

## Question

Does the committed baseline and the T42b claim reproduce on the pinned commit? T42b says
`e8.v1.d64.b8.q7.r5` (7+5) gains **+0.60 recall@10 points** over the default
`e8.v1.d64.b8.q6.r5` (6+5) for **+8 B/code** on sklearn digits, 1,197 fit / 600 queries,
seeds 7/11/23. Before trusting any new candidate I want to know what a real, reproducible
effect looks like here.

## Hypothesis (written before the run)

*The baseline lane sweep and the T42b recall delta reproduce within build noise on
`8f087c32d6352b8919335032c318f034d3313314`; the +0.60 point estimate is a single-build
number, not an exact constant.*

What would refute it: a different corpus hash, a different Pareto lane set, or a recall delta
of the wrong sign or a different order of magnitude.

## Method

Pinned: `dhaupin/mycelium` at `8f087c32d6352b8919335032c318f034d3313314` (v0.4.0), numpy
2.5.5, scikit-learn 1.10.0. No network.

```sh
pip install -e ".[experiments]"
python -m experiments.lane_sweep --force            # baseline, 64D synthetic fixed corpus
python -m experiments.lane_second_corpus            # T42b: digits 1197/600, seeds 7/11/23
python -m experiments.lane_node_conformance         # Node reads the 7+5 bytes
```

`lane_sweep` writes `labs/data/lane_sweep_report.json` and `lane_scores.jsonl`; the copy here
is `report.json`, unedited. `lane_second_corpus` writes `labs/data/lane_second_corpus.json`;
the copy is `receipts/second_corpus.json`. `lane_node_conformance` writes
`labs/data/lane_node_conformance.json`; the copy is `receipts/node_conformance.json`. The
harness writes fixed paths, so restore the checkout afterwards
(`git checkout -- labs/data`); the thread keeps its own copies.

## Numbers

Baseline (`lane_sweep --force`, 64D, 128 samples, 8 clusters, seed 33, corpus
`e2c290ba…`): 56 candidates, 56 passed, 0 failed, **15 Pareto lanes**, best bytes 16 B, best
MSE 7e-08. The Pareto lane set is identical to the committed L36 table. Per-lane MSE differs
from the committed report only in the last bits (largest relative gap ≈ 2.5e-4 on a near-zero
MSE); bytes and self-hit are exact.

T42b (`lane_second_corpus`, digits `fccc407a…` for seed 7): 168/168 lane evaluations passed.
MSE reproduces **exactly**:

| lane | bytes | mean MSE | mean recall@10 | committed recall@10 |
| --- | ---: | ---: | ---: | ---: |
| 6+5 (default) | 93 | 0.01125298 | 0.990167 | 0.988556 |
| 7+5 (candidate) | 101 | 0.00264390 | 0.995611 | 0.994556 |
| delta | +8 | −0.00860908 | **+0.544 pts** | +0.600 pts |

Per-seed delta: seed 7 +0.517, seed 11 +0.533, seed 23 +0.583 points (committed: +0.667,
+0.500, +0.633). So the effect is real and the same size, but the mean lands at +0.544, not
+0.600. The MSE is identical to eight decimals; only recall moved, because a different numpy
build changes a few quantization ties in the decoded codes and therefore a few top-10 sets.

Node conformance: `lane_node_conformance` loads Python's 256-vector 7+5 `MYCS3` in Node,
reports `code_nbytes = 101` on both sides, and returns the same top-1 (`node-000`). The
stronger byte-identity check in `receipts/conformance.json` re-encodes 256 deterministic
vectors in Python and Node from the same fitted parameters: the code bytes are **identical**
and the decoded float64 vectors match **exactly** (max abs diff 0.0).

## What this supports and what it refutes

Supports: the harness is warm and deterministic; a +0.5-point recall effect for +8 B is the
real scale here; 7+5 is genuinely more accurate than 6+5 on digits.

Refutes: that +0.60 is a reproducible constant. It is a single-build point estimate; the
reproduced value on this stack is **+0.544**. A maintainer should treat the T42b number as
"≈ +0.5 to +0.6 points", not +0.60 exactly.

## Next step

The 7+5 candidate is **off the Pareto front** of the pinned synthetic sweep at both 64D and
128D (dominated at 101 B by `e8 6+6`). That is the starting point for `residual-knee-56`.
