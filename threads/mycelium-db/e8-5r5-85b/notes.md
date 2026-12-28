# 85 B e8 5+5: the upper knee

## Question

The low-byte curve has a knee at 64 B (d4 q8) and a top at 93 B (e8 6+5). The
85 B point e8 5+5 was measured only as a curve probe. Is 5+5 the best split at
85 B, and is 85 B a real Pareto point rather than a dominated midpoint?

## Hypothesis (written before the run)

*At 85 B, e8 5+5 is the best of the seven legal e8 base/residual splits, and it
sits on the Pareto frontier between 64 B and 93 B: within about 0.22 recall
points of 93 B for 8 fewer bytes.* What would refute it: another 85 B split with
a higher four-corpus mean, or a lane with at most 85 B that matches or beats it
on recall.

MSE was measured but is not the ranking axis. It is reported because the 93 B
lane has much lower MSE.

## Method and pins

* `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code 0.5.1,
  harness 1, no network.
* Lane: `e8.v1.d64.b8.q5.r5.t1-hadamard-s123` (85 B).
* Split sweep at 85 B: q2.r8, q3.r7, q4.r6, q5.r5, q6.r4, q7.r3, q8.r2.
  All are 85 B; `residual_bits` is capped at 8 and `base_bits` at 8.
* Transform seeds 1, 7, 42, 123; data seeds 7, 11, 23 on every corpus.
* Digits: 1,197 fit / 600 queries. Text: repo-markdown LSA, 900 fit / 300
  queries. SIFT: 10,000 fit / 1,000 queries, PCA to 64D. MNIST: 5,000 fit / 500
  queries, PCA to 64D.
* `report.json` is the unedited 64D `lane_sweep --force --transform hadamard
  --transform-seed 123` output. The lane is on the synthetic Pareto front at
  85 B with MSE `4.6063e-04`.
* Conformance: 256 vectors, Python and Node, 85 B, identical encode and exact
  decode.
* Arena validator reproduces 85 B and MSE `4.60630e-04`.

## Numbers

### Split sweep at 85 B

Transform seed 123, three data seeds per corpus.

| split | digits | text | SIFT-PCA64 | MNIST-PCA64 | mean | digits MSE | SIFT MSE |
|---|---:|---:|---:|---:|---:|---:|---:|
| **q5.r5** | **0.994389** | 0.998111 | **0.995433** | **0.997000** | **0.996233** | 0.00363 | **1.4198** |
| q4.r6 | 0.993445 | 0.998222 | 0.994533 | 0.996733 | 0.995733 | 0.00378 | 1.5245 |
| q6.r4 | 0.994333 | **0.998333** | 0.994233 | 0.996000 | 0.995725 | 0.00413 | 1.5292 |
| q3.r7 | 0.994500 | 0.997778 | 0.994333 | 0.995667 | 0.995569 | 0.00413 | 2.0143 |
| q7.r3 | 0.992833 | 0.997778 | 0.993967 | 0.995800 | 0.995094 | 0.00544 | 2.0184 |
| q2.r8 | 0.995334 | 0.996778 | 0.992200 | 0.994800 | 0.994778 | 0.00179 | 3.6484 |
| q8.r2 | 0.990222 | 0.996667 | 0.991033 | 0.994267 | 0.993047 | 0.01134 | 4.4606 |

5+5 is the mean winner and the MSE winner among the top splits. The nearest
challengers, 4+6 and 6+4, are 0.050 points behind on mean at this transform seed
and worse on SIFT and MNIST MSE. A high base with a thin residual (q8.r2) is
clearly worse.

The 0.050-point edge is not robust to transform seed. Rerunning the top three
splits at transform seeds 1, 7 and 42 gives:

| split | seed 1 | seed 7 | seed 42 | seed 123 | four-seed mean |
|---|---:|---:|---:|---:|---:|
| **q5.r5** | 0.995736 | 0.995692 | 0.995692 | **0.996233** | **0.995838** |
| q4.r6 | **0.996083** | 0.995489 | **0.995839** | 0.995733 | 0.995786 |
| q6.r4 | 0.995667 | **0.995800** | 0.995664 | 0.995725 | 0.995714 |

5+5 leads 4+6 by only **0.0052 points** and 6+4 by **0.0124 points** over four
seeds; the top three are within 0.0124 points, well inside the 0.054-point
transform-seed span. Treat the split as near-tied. 5+5 is the measured winner and
the MSE winner at the pre-registered seed, so it is the candidate, but the
honest claim is "any of 5+5, 4+6 or 6+4 is defensible", not "5+5 is a robust
split win".

### Transform-seed stability

| transform seed | digits | text | SIFT-PCA64 | MNIST-PCA64 | mean |
|---|---:|---:|---:|---:|---:|
| 1 | 0.994278 | 0.997667 | 0.994600 | 0.996400 | 0.995736 |
| 7 | 0.993389 | 0.998111 | 0.994933 | 0.996333 | 0.995692 |
| 42 | 0.993500 | 0.998000 | 0.995267 | 0.996000 | 0.995692 |
| 123 | 0.994389 | 0.998111 | 0.995433 | 0.997000 | 0.996233 |
| **mean** | **0.993889** | **0.997972** | **0.995058** | **0.996433** | **0.995838** |

Span across transform seeds: **0.054 points**. The lane is stable.

### Where it sits

| lane | B | mean recall@10 | delta vs 85 B |
|---|---:|---:|---:|
| d4 q8 Hadamard | 64 | 0.987753 | -0.808 |
| e8 4+5 Hadamard | 77 | 0.991217 | -0.462 |
| **e8 5+5 Hadamard** | **85** | **0.995838** | **0** |
| e8 6+5 Hadamard | 93 | 0.998017 | +0.218 |

Marginal return:

| step | delta points | bytes | points per byte |
|---|---:|---:|---:|
| 64 → 77 | +0.346 | 13 | 0.000267 |
| 77 → 85 | +0.462 | 8 | **0.000578** |
| 85 → 93 | +0.218 | 8 | 0.000272 |

85 B is the upper knee: the 77 → 85 step buys twice the recall per byte of
either neighbouring step. It is a genuine Pareto point because no lane at or
below 85 B matches its recall, and 93 B needs 8 more bytes for 0.218 points.

### Against the 93 B default

The 93 B default (e8 6+5 identity) has mean recall `0.995381`. The 85 B lane is
`+0.0457` points on the mean with 8 fewer bytes, but the corpus split is mixed:

| corpus | 93 B default | 85 B Hadamard | delta points |
|---|---:|---:|---:|
| digits | 0.990167 | 0.994389 | **+0.422** |
| text | 0.998222 | 0.998111 | -0.011 |
| SIFT-PCA64 | 0.996200 | 0.995433 | -0.077 |
| MNIST-PCA64 | 0.996933 | 0.997000 | +0.007 |
| mean | 0.995381 | **0.995838** | **+0.046** |

So the claim is a mean/bytes Pareto claim, not a universal corpus win. Text and
SIFT are effectively flat or slightly negative.

### Cross-domain text check: AG News

A fifth corpus, not in the four-corpus mean: AG News LSA at 64D, 3,000 fit /
600 queries, three deterministic splits (seeds 7, 11, 23). It is independent of
the repo-markdown text corpus.

| lane | B | AG News recall@10 |
|---|---:|---:|
| d4 q8 Hadamard | 64 | 0.9914 |
| e8 4+5 Hadamard | 77 | 0.9941 |
| **e8 5+5 Hadamard** | **85** | **0.9972** |
| e8 6+5 identity (default) | 93 | 0.9983 |
| e8 5+6 Hadamard | 93 | 0.9985 |
| e8 6+5 Hadamard | 93 | 0.9991 |

On AG News the 85 B lane is 0.11 points below the 93 B default and 0.19 points
below the 93 B Hadamard lane. That is a small gap at near-saturated recall, but
it is a stable negative result for the idea that 85 B wins text universally. It
does not touch the four-corpus mean or the Pareto ordering: 85 B still buys
recall with bytes, and 93 B still buys the last 0.19 points.

## Result

Partially supported: 5+5 is the best of the seven legal 85 B splits at the
pre-registered seed and the MSE winner, but its edge over 4+6 and 6+4 is only
0.005-0.012 points over four transform seeds. The split is near-tied; 5+5 is the
measured winner, not a robust split effect.

Supported for the frontier hypothesis: 85 B is Pareto. It gives up 0.218 points
to 93 B for 8 fewer bytes, and the 77 → 85 marginal is the strongest step above
64 B.

Not supported: universal improvement over the 93 B default. Text and SIFT are
slightly below it; the mean gain comes from digits and MNIST. The synthetic MSE
`4.6063e-04` is 4.5x the 93 B lane's `1.027e-04`, so this is a recall/bytes
candidate, not an MSE candidate.

Status `verified`: the arena reproduces 85 B and MSE `4.60630e-04`; Python and
Node produce identical bytes and exact decode.

## Reproduce

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --force --transform hadamard --transform-seed 123 --out /tmp/e8-5r5-85.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --pca 64 \
  --train 10000 --queries 1000 --seed 7 \
  --lanes e8.v1.d64.b8.q5.r5 --transform hadamard --transform-seed 123 \
  --out /tmp/sift-85.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/eval_generic_lanes.py --corpus digits \
  --lanes e8.v1.d64.b8.q5.r5.t1-hadamard-s123 --seeds 7,11,23 \
  --transform hadamard --transform-seed 123 --out /tmp/digits-85.json
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/e8-5r5-85b/receipts/check.json \
  .venv/bin/python -m tools.theorums check e8-5r5-85b
```

## Caveats

* SIFT and MNIST are PCA-64 views, not native 64D; digits are native pixels and
  text is LSA.
* Text and SIFT are at or slightly below the 93 B default; do not read the mean
  gain as a per-corpus win. The independent three-seed AG News check also puts
  85 B below both 93 B lanes (-0.11 vs default, -0.19 vs Hadamard).
* 77 B is e8 4+5, which wins the 77 B split sweep; 85 B is e8 5+5, which wins
  the 85 B split sweep by a margin small enough that 4+6 and 6+4 are tied in
  practice. The 77 B point has its own seed sweep in the d4 thread's
  low-byte curve.
* No default lane, collection, or release constant is changed.
