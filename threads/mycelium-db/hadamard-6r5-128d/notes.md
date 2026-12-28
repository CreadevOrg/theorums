# Hadamard 6+5 at 128D

## Question

The same-bytes Hadamard result at 64D is strong: `e8 6+5` with Hadamard seed 123
beats the identity default on all four corpora at 93 B (`hadamard-6r5-93b`). The
128D default is also `e8 6+5` at 182 B. Does the transform transfer to 128D, where
the vectors are twice as long and the per-block variance is already closer to
uniform?

## Hypothesis (written before the run)

*Hadamard seed 123 on the 128D `6+5` split improves recall on both real 128D
corpora at the same 182 B, and does not worsen MSE.* What would refute it: a mean
recall gain at or below zero on either corpus, a negative seed on either corpus, or
a mean MSE regression on either corpus.

## Method and pins

* `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code 0.5.1,
  harness 1.
* SIFT-128 native dimension, 10,000 fit / 1,000 queries, seeds 7, 11, 23; corpus
  hashes `85689838...`, `7f3754c9...`, `50e5bde4...`.
* MNIST-784 reduced to 128D by PCA, 5,000 fit / 500 queries, seeds 7, 11, 23;
  hashes `e040d3bc...`, `65492801...`, `c3049a2e...`.
* Fixed-128 synthetic, 96 fit / 24 queries, profile hash
  `c8b8ff35ec0178218c555d1cdac79a4fbf5b6acf589ff092a4ba1692d0595cb6`;
  `report.json` is the unedited `lane_sweep --profile fixed-128 --force
  --transform hadamard --transform-seed 123` report.
* Conformance: 256 vectors, Python and Node, 182 B, exact encode/decode.
* Arena validator: `verify_submission` reproduces 182 B and MSE `5.492e-05`.

## Numbers

SIFT-128, three-seed means:

| lane | B | recall@10 | MSE |
|---|---:|---:|---:|
| default `6+5` | 182 | 0.997900 | 0.456909 |
| `6+5` Hadamard | 182 | **0.998233** | 0.458937 |

Per-seed recall: `0.9986 -> 0.9983`, `0.9976 -> 0.9979`, `0.9975 -> 0.9985`.
The first seed is a loss; the mean gain is +0.033 points. Per-seed MSE:
`0.4452 vs 0.4711`, `0.4673 vs 0.4536`, `0.4643 vs 0.4460`; two of three seeds
regress and the mean is 0.44% worse.

MNIST-PCA128, three-seed means:

| lane | B | recall@10 | MSE |
|---|---:|---:|---:|
| default `6+5` | 182 | 0.996733 | 63.3512 |
| `6+5` Hadamard | 182 | **0.998800** | **11.9528** |

All three MNIST seeds improve recall (`0.9958 -> 0.9982`, `0.9972 -> 0.9992`,
`0.9972 -> 0.9990`) and all three lower MSE by roughly 80%.

Fixed-128 synthetic: both lanes self-hit 1.000; MSE rises from `4.554e-05` to
`5.492e-05`. As at 64D, the isotropic corpus is not the evidence.

## Result

The general 128D transfer is refuted. SIFT recall is a statistical wash with one
negative seed and a small mean MSE regression; only MNIST-PCA128 shows a large,
per-seed, same-bytes win. The honest statement is corpus-dependent: Hadamard
`6+5` is a strong 64D default candidate and a strong MNIST-PCA128 candidate, but
not a SIFT-128 candidate at 182 B.

Status `abandoned` for the "Hadamard transfers to 128D generally" hypothesis. The
MNIST result is recorded because it is real and might justify a per-corpus lane
choice later, but it does not justify a 128D default change.

## Reproduce

The runners are in `receipts/real_eval.py` and `receipts/conformance.py`.

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --profile fixed-128 --force --transform hadamard --transform-seed 123 --out /tmp/fixed-128-hadamard.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --pca 0 \
  --train 10000 --queries 1000 --seed 7 --lanes e8.v1.d128.b8.q6.r5 \
  --transform hadamard --transform-seed 123 --out /tmp/sift128-seed7.json
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/hadamard-6r5-128d/receipts/check.json \
  .venv/bin/python -m tools.theorums check hadamard-6r5-128d
```

## Caveats

* The transform seed is 123 only. A seed sweep at 64D showed seed choice can move
  the mean by about 0.01 points; a SIFT-128 mean of +0.033 points is within that
  range.
* SIFT-128 is native 128D, while MNIST is PCA-128. The two corpora are not a
  matched pair.
* No default lane, collection, or release constant is changed.
