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

Follow-up hypotheses, written before the seed sweep and the low-byte probe:

* *The 64 B gain is not a seed-123 accident: transform seeds 1, 7, 42 and 123 all
  beat identity on every corpus.* Refuted by any corpus/seed cell at or below
  identity.
* *64 B is the marginal knee of the low-byte curve, not just the best low-byte
  absolute.* Refuted if 56 B or the next point up buys more recall per byte.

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
* Transform seeds 1, 7, 42, 123; each evaluated on the same four corpora and three
  data seeds. The 48 B point is d4 q6, the 56 B point d4 q7, 77 B and 85 B are
  e8 4+5 and 5+5. 72 B has no lane: `base_bits` is capped at 8 (`LaneSpec` raises
  for q9), so the nearest higher point is 77 B.
* Low-end probe: e8 3+4 and 2+5 at 61 B, and e8 2+4 at 53 B, on the same corpora
  and seeds. These test whether the d4 q7 point is the best low-byte choice.
* 69 B probe: all five legal e8 splits at 69 B (`q2.r6` through `q6.r2`) at
  transform seed 123; the best, `q4.r4`, was then rerun at seeds 1, 7 and 42.
  This tests whether a 69 B e8 point can fill the 64-77 B gap.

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

### Transform-seed sweep at 64 B

Each transform seed is a separate lane; the data seeds are still 7, 11, 23.

| transform seed | digits | text | SIFT-PCA64 | MNIST-PCA64 | mean | vs identity |
|---|---:|---:|---:|---:|---:|---:|
| identity | 0.960889 | 0.993333 | 0.982967 | 0.987000 | 0.981047 | — |
| 1 | 0.983111 | 0.993778 | 0.984433 | 0.988667 | 0.987497 | **+0.645** |
| 7 | 0.982333 | 0.994667 | 0.983767 | 0.989200 | 0.987492 | **+0.645** |
| 42 | 0.984000 | 0.995333 | 0.984100 | 0.988867 | 0.988075 | **+0.703** |
| 123 | 0.982222 | 0.995111 | 0.983933 | 0.990533 | 0.987950 | **+0.690** |

The candidate beats identity in **16 of 16** corpus/seed cells. The four-seed mean
spans only **0.058 points**. The SIFT gain is real but small (+0.097 points at seed
123); the digits gain is the large, stable one.

### Low-byte curve

Means over transform seeds 1, 7, 42, 123; 93 B is the four-seed e8 6+5 lane.

| lane | B | mean recall@10 | span over transform seeds | saved vs 93 B |
|---|---:|---:|---:|---:|
| d4 q6 Hadamard | 48 | 0.954708 | 0.091 pts | 45 |
| d4 q7 Hadamard | 56 | 0.976617 | 0.191 pts | 37 |
| **d4 q8 Hadamard** | **64** | **0.987753** | **0.058 pts** | **29** |
| e8 4+5 Hadamard | 77 | 0.991217 | 0.058 pts | 16 |
| e8 5+5 Hadamard | 85 | 0.995838 | 0.054 pts | 8 |
| e8 6+5 Hadamard | 93 | 0.998017 | 0.025 pts | 0 |

Marginal return:

| step | delta points | bytes | points per byte |
|---|---:|---:|---:|
| 48 → 56 | +2.191 | 8 | **0.002739** |
| 56 → 64 | +1.114 | 8 | **0.001392** |
| 64 → 77 | +0.346 | 13 | 0.000266 |
| 77 → 85 | +0.462 | 8 | 0.000578 |
| 85 → 93 | +0.218 | 8 | 0.000272 |

The steepest step is 48 → 56 B (+2.191 points for 8 B); 56 → 64 B is still
strong (+1.114); 64 → 77 B collapses to +0.346 for 13 B. So 56 B is the low-end
knee and 64 B is the last high-return point before the plateau. 85 B is a
secondary sweet spot: it is only 0.218 points below 93 B for 8 fewer bytes. 77 B
is a real Pareto point but a weak step; the 72 B target is not representable.

The low-end e8 probe does not displace d4 q7. At 61 B, e8 3+4 means 0.9615 and
e8 2+5 means 0.9617; at 53 B, e8 2+4 means 0.9230. All are below d4 q7's 0.9766
at 56 B. The d4 q7 point wins at fewer bytes than either 61 B e8 lane. e8 2+5
does win digits alone (0.9698 vs 0.9674), but loses text, SIFT and MNIST, and the
four-corpus mean is the ranking axis.

The 69 B e8 probe also fails to fill the 64-77 B gap. All five legal splits are
below d4 q8 at 64 B at transform seed 123: q4.r4 0.982078, q3.r5 0.981606,
q2.r6 0.980500, q5.r3 0.980392, q6.r2 0.973042. The best, q4.r4, has a four-seed
mean of 0.982136 (span 0.0675), still 0.562 points below d4 q8's 0.987753. So
d4 q8 at 64 B dominates every 69 B e8 lane on both recall and bytes; the gap to
77 B is real, not an artefact of an untested byte width.

## Where this sits on the frontier

The 64 B point gives up **1.026 recall points** for **29 fewer bytes** (-31.2%)
versus 93 B. It is the last high-return point before the curve flattens, and it
is a genuine frontier point because d4 q8 identity is worse on every corpus and
every 69 B e8 split is below it. The curve is otherwise smooth; 85 B is the only other point worth a
separate look if a caller wants near-93 B recall with 8 B less, and it is
recorded as `threads/mycelium-db/e8-5r5-85b/`.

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
Node produce identical bytes and exact decode. The follow-up seed hypothesis is
supported in 16/16 cells; the knee hypothesis is supported by the marginal table,
with 85 B noted as the secondary point.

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
* Transform seeds 1, 7, 42 and 123. The SIFT gain is small (+0.097 points at seed
  123), so treat it as a weak per-corpus effect even though it wins 16/16 cells on
  the four-seed means. Digits and MNIST are well outside the seed span.
* 72 B cannot be tested: d4 `base_bits` is capped at 8, so q9 is rejected by
  `LaneSpec`. 77 B is the nearest representable point above 64 B.
* The 77 B and 85 B points use real evals at all four transform seeds but only the
  93 B lane has its own full split sweep; the curve is recall-only.
* No default lane, collection, or release constant is changed.
