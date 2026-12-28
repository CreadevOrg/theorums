# Hadamard on d4 q8: a 64 B low-byte point

## Question

The 93 B e8 6+5 Hadamard lane is the current same-bytes winner, but it spends 93 B
per code. d4 q8 is 64 B per code and loses recall. The kernel thread
`kernel-d4-vs-e8` showed d4 owns the low-byte end with identity. Does the Hadamard
transform, which helps e8 most on real corpus blocks, also lift d4 q8 at its fixed
64 B?

## Hypothesis (written before the run)

*At 64 B, d4 q8 with Hadamard seed 123 raises recall@10 over identity d4 q8 on all
four corpora, with no extra byte.* What would refute it: any corpus mean recall at
or below identity, or a lane that needs more than 64 B to show the gain.

MSE was measured but was not part of the recall hypothesis. It is reported in full
because the SIFT result goes the other way.

## Method and pins

* `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code 0.5.1,
  harness 1, no network.
* Lane: `d4.v1.d64.b4.q8.t1-hadamard-s123`; identity comparator
  `d4.v1.d64.b4.q8`. Both are 64 B; d4 has no residual field at q8.
* Digits: 1,197 fit / 600 queries, seeds 7, 11, 23.
* Text: repo-markdown LSA at 64D, seeds 7, 11, 23.
* SIFT: 10,000 fit / 1,000 queries, PCA to 64D, seeds 7, 11, 23.
* MNIST: 5,000 fit / 500 queries, PCA to 64D, seeds 7, 11, 23.
* `report.json` is the unedited 64D `lane_sweep --force --transform hadamard
  --transform-seed 123` output. d4 q8 Hadamard is on the Pareto front at 64 B.
* Conformance: 256 vectors, Python and Node, 64 B, identical encode and exact
  decode.
* Arena validator reproduces 64 B and MSE `3.217760e-03`.

## Numbers

Three-seed means. Recall@10 first:

| corpus | d4 q8 identity | d4 q8 Hadamard | delta points | per-seed winner |
|---|---:|---:|---:|---|
| digits | 0.960889 | **0.982222** | **+2.133** | 3/3 |
| text | 0.993333 | **0.995111** | +0.178 | 3/3 |
| SIFT-PCA64 | 0.982967 | **0.983933** | +0.097 | 2 wins, 1 tie |
| MNIST-PCA64 | 0.987000 | **0.990533** | +0.353 | 3/3 |
| mean | 0.981047 | **0.987950** | **+0.690** | |

MSE, same runs:

| corpus | identity | Hadamard | change |
|---|---:|---:|---:|
| digits | 0.172523 | **0.031337** | -81.8% |
| text | 9.9997e-05 | **7.5160e-05** | -24.8% |
| SIFT-PCA64 | **12.7138** | 13.5535 | +6.6% |
| MNIST-PCA64 | 376.002 | **353.046** | -6.1% |
| fixed-64 synthetic | **3.012e-03** | 3.2178e-03 | +6.8% |

All SIFT MSE seeds are worse, not a mean artifact. The recall hypothesis is
supported; a "no MSE regression" version would have been refuted by SIFT and the
synthetic corpus. As with the e8 lanes, synthetic MSE would reject a real gain.

## Where this sits on the frontier

| lane | B | mean recall@10 | mean bytes saved vs 93 B |
|---|---:|---:|---:|
| d4 q7 Hadamard | 56 | 0.976592 | 37 |
| **d4 q8 Hadamard** | **64** | **0.987950** | **29** |
| e8 6+5 Hadamard | 93 | 0.998067 | 0 |

The 64 B point gives up 1.012 recall points for 29 fewer bytes (-31.2%). Moving
from 56 B to 64 B buys +1.136 points for 8 B; moving from 64 B to 93 B buys
+1.012 points for 29 B. The 64 B point is the knee of that curve, and it is a
genuine frontier point because d4 q8 identity is worse on every corpus.

This is a low-byte candidate, not a replacement for the 93 B lane. A caller that
needs the last point of recall should stay on 93 B e8 6+5 Hadamard; a caller that
can spend 64 B gets 98.8% mean recall on four corpora.

## Result

Supported for recall: Hadamard lifts d4 q8 at fixed 64 B on all four corpora,
including three per-seed wins on digits and MNIST. The step is largest on digits
(+2.13 points, MSE -81.8%), which fits the variance-equalisation story: d4 blocks
of four coordinates benefit more when the transform mixes energy across the block.

Not supported: MSE is not universally better. SIFT MSE regresses 6.6% and
synthetic MSE 6.8%. The lane is a recall/bytes candidate, not an MSE candidate.

Status `verified`: the arena reproduces 64 B and MSE `3.217760e-03`; Python and
Node produce identical bytes and exact decode.

## Reproduce

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --force --transform hadamard --transform-seed 123 --out /tmp/d4-hadamard-64.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --pca 64 \
  --train 10000 --queries 1000 --seed 7 --lanes d4.v1.d64.b4.q8 \
  --transform identity --out /tmp/sift-id.json
# repeat with --transform hadamard --transform-seed 123
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/d4-hadamard-64b/receipts/check.json \
  .venv/bin/python -m tools.theorums check d4-hadamard-64b
```

## Caveats

* d4 q8 has no residual bits, so this is a pure base-quantizer comparison; there is
  no residual budget to rebalance.
* SIFT and MNIST are PCA-64 views, not native 64D; digits are native pixels and text
  is LSA.
* Transform seed 123 only. The 93 B e8 seed sweep showed a 0.025-point span across
  seeds, so a 0.097-point SIFT gain should be treated as small; the digits and
  MNIST gains are far outside that span.
* No default lane, collection, or release constant is changed.
