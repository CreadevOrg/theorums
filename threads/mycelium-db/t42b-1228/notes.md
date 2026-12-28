# T42b on the current pin: the warm baseline, and +0.54 not +0.60

## Question

Before trusting a new candidate, reproduce the committed baseline and the T42b claim on the
current staging checkout. T42b says `e8.v1.d64.b8.q7.r5` (7+5) gains **+0.60 recall@10 points**
over the default `e8.v1.d64.b8.q6.r5` (6+5) for **+8 B/code** on sklearn digits, 1,197 fit /
600 queries, seeds 7/11/23. This is the warm-up: what does a real, reproducible effect look
like on this harness?

## Hypothesis

*The baseline sweep and the T42b recall delta reproduce within build noise on the pinned
checkout; the +0.60 point estimate is a single-build number, not an exact constant.*

What would refute it: a different corpus hash, a different Pareto lane set, a failed lane, or
a recall delta of the wrong sign or a different order of magnitude.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, Node 24.22.3. No network.

```sh
python -m experiments.lane_sweep --force \
  --out report.json --scores-out scores-64.jsonl
python -m experiments.lane_second_corpus
python -m experiments.lane_node_conformance
python receipts/conformance.py --kernel e8 --dim 64 --base 7 --residual 5 \
  --mycelium /workspace/mycelium --out receipts/conformance.json
```

`report.json` is the unedited 64D `lane_sweep` output. `receipts/second_corpus.json` is the
unedited digits report; `receipts/node_conformance.json` is the snapshot check; the stronger
re-encode check is `receipts/conformance.json`. The harness writes fixed paths under
`labs/data`, so the checkout was restored afterwards; the thread keeps its own copies.

## Numbers

Baseline (`lane_sweep --force`, 64D, 128 samples, 8 clusters, seed 33, corpus `e2c290ba…`):
**56 candidates, 56 passed, 0 failed, 15 Pareto lanes**, best bytes 16 B, best MSE 7e-08.
The Pareto set is the committed L36 table; per-lane MSE differs only in the last bits.

T42b (`lane_second_corpus`, digits, 3 seeds, 168/168 lane evaluations passed):

| lane | bytes | mean MSE | mean recall@10 |
| --- | ---: | ---: | ---: |
| 6+5 (default) | 93 | 0.01125298 | 0.990167 |
| 7+5 (T42b candidate) | 101 | 0.00264390 | 0.995611 |
| delta | +8 | -0.00860908 | **+0.544 points** |

Per-seed candidate minus default: seed 7 **+0.517**, seed 11 **+0.533**, seed 23 **+0.583**
points. The MSE reproduces to eight decimals; only recall moves, because a different numpy
build changes a few quantization ties and therefore a few top-10 sets.

Node conformance: the 7+5 snapshot carries `code_nbytes = 101` on both sides, Node returns the
same top-1 (`node-000`), and the stronger re-encode check reports identical code bytes and
exact decoded float64 vectors (max abs diff 0.0).

### Beyond digits: SIFT and MNIST at 64D

Two real corpora, PCA-64 fit on the training split, exact top-10 truth, mean over seeds
7/11/23 (`receipts/real_evidence.json`):

| corpus | 6+5 (93 B) | 7+5 (101 B) | delta | MSE change |
|---|---:|---:|---:|---:|
| SIFT-PCA64, 10k/1k | 0.996200 | **0.998433** | **+0.223 points** | 0.710111 -> 0.171712 (-75.8%) |
| MNIST-PCA64, 5k/500 | 0.996933 | **0.998267** | **+0.133 points** | 31.493068 -> 7.652080 (-75.7%) |

The +8 B effect therefore is not digit-specific. At the same 101 B, 7+5 is also the best
recall lane on SIFT (4+8 is 0.998200; 6+6 is 0.998400) and trails only 4+8 by 0.007 points on
MNIST, while 6+6 has lower MSE on both. The honest 101 B statement is that 7+5, 6+6 and 4+8
are a near-tie whose winner depends on the corpus; 7+5's advantage over the 93 B default is
the robust part.

## What this supports and what it refutes

Supports: the harness is warm and deterministic on the current pin; a +0.5-point recall effect
for +8 B is the real scale here; 7+5 is genuinely more accurate than 6+5 on digits and on two
real 64D corpora, with roughly 76% lower MSE.

Refutes: that +0.60 is a reproducible constant. It is a single-build point estimate; the
reproduced value on this stack is **+0.544**. The T42b number should be read as "about +0.5 to
+0.6 points", not +0.60 exactly. The candidate also sits off the MSE Pareto front at 101 B
(6+6 has lower MSE at the same bytes) and, on the recall side, 4+8 beats it on digits while
7+5 and 6+6 edge 4+8 on SIFT; this thread is a reproduction, not a promotion claim.

## Status and next step

`verified`: the corrected claim (+0.544 points at +8 B) reproduces, and the 7+5 lane is on the
fixed corpus. The default lane is unchanged; promotion is the maintainer's call.

Next: the 93 B and 101 B recall candidates are separate threads (`residual-4r7-93b`,
`real-4r7-64`, `low-base-4r8-101b`); this thread is the control that says how large a real
recall effect is on the pinned harness.
