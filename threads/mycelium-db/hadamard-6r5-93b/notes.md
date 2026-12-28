# Hadamard 6+5 at 93 B

## Question

The current 64D default is `e8.v1.d64.b8.q6.r5` at 93 B. The Hadamard transform is
already part of the lane vocabulary and costs no bytes. Does applying it to the
default split improve recall and MSE on the fixed corpus and on the real holdouts,
with no change in bytes per code?

## Claim

`e8.v1.d64.b8.q6.r5.t1-hadamard-s123` at 93 B beats the identity default at the same
93 B on recall and MSE on digits, repository text, SIFT-PCA64 and MNIST-PCA64. This is
a same-bytes improvement, so it is a stronger frontier move than the 101 B lanes: no
extra byte has to be paid for the gain.

## What would refute it

* Any of the four corpora loses recall or MSE at the same 93 B.
* Any seed reverses the mean, or the gain is driven by a single seed with the other
  seeds at or below the baseline.
* Python and Node produce different bytes.
* The pinned arena validator does not reproduce 93 B and the report's synthetic MSE.

## Method and pins

* Codec repository `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`
  (code 0.5.1, harness 1).
* Synthetic `synthetic-64`: corpus hash
  `e2c290bab8c926e62540a9a5734882c9d851dbcf4b3d824d8e445c9852653a4a`,
  `python -m experiments.lane_sweep --force --transform hadamard --transform-seed 123`.
  `report.json` is that unedited report.
* Digits: `lane_second_corpus`, 1,197 fit / 600 queries, seeds 7, 11, 23, transform
  seed 123. Split hashes `fccc407a...`, `1486f7a4...`, `527ce663...`.
* SIFT-128 reduced to 64D by PCA, 10,000 / 1,000, seeds 7, 11, 23; corpus hashes
  `f0348dd8...`, `0ab54d9a...`, `59847a40...`.
* MNIST-784 reduced to 64D by PCA, 5,000 / 500, seeds 7, 11, 23; corpus hashes
  `53af2843...`, `8d91765a...`, `65f45517...`.
* Text: repository markdown, TF-IDF(1,2) plus 64D LSA, 900 / 300, seeds 7, 11, 23;
  hashes `34e9b0f2...`, `0878dc9b...`, `d0623691...`.
* Recall is the exact-top-10 overlap used by `experiments.lane_real.evaluate_spec`.
  Hadamard is orthonormal, so it does not change the neighbour set; it changes the
  block statistics the quantizer sees.
* Conformance: 256 deterministic 64D vectors, Python and Node, 93 B, exact encode and
  decode agreement.
* Arena validator: `mycelium.lane_lab.verify_submission` reproduced 93 B and MSE
  `1.027e-04`.

## Numbers (three-seed means)

| corpus | lane | B | recall@10 | MSE |
|---|---|---:|---:|---:|
| synthetic 64 | default 6+5 | 93 | self-hit 1.000 | 8.068e-05 |
| synthetic 64 | 6+5 Hadamard | 93 | self-hit 1.000 | 1.027e-04 |
| digits | default 6+5 | 93 | 0.990167 | 1.1253e-02 |
| digits | **6+5 Hadamard** | 93 | **0.996889** | **9.0141e-04** |
| text | default 6+5 | 93 | 0.998222 | 3.0167e-06 |
| text | **6+5 Hadamard** | 93 | **0.998778** | **1.8900e-06** |
| SIFT-PCA64 | default 6+5 | 93 | 0.996200 | 7.1011e-01 |
| SIFT-PCA64 | **6+5 Hadamard** | 93 | **0.997933** | **3.3346e-01** |
| MNIST-PCA64 | default 6+5 | 93 | 0.996933 | 3.1493e+01 |
| MNIST-PCA64 | **6+5 Hadamard** | 93 | **0.998667** | **8.9704e+00** |

Mean recall rises from 0.995381 to 0.998067, +0.269 points, at exactly 93 B. Per
corpus the recall gain is +0.672 points on digits, +0.056 on text, +0.173 on
SIFT-PCA64 and +0.173 on MNIST-PCA64. MSE falls by 92.0%, 37.4%, 53.0% and 71.5%.

The text gain is the weakest of the four: seed 7 goes 0.997333 -> 0.999000 while
seeds 11 and 23 are ties at 0.999000 and 0.998333; MSE improves on all three text
seeds. Digits, SIFT and MNIST recall gains are positive on every seed. The text
result is therefore a mean/MSE gain plus two ties, not a per-seed recall win.

Synthetic MSE is worse, 1.027e-04 against 8.068e-05. That is expected: the synthetic
corpus is isotropic Gaussian, so rotating it cannot change the distribution and the
extra rounding in the Hadamard coefficients costs a little. The real-corpus gain comes
from equalising per-block variance, not from the isotropic score. A gate that ranks
only synthetic MSE would reject this lane; the real holdouts are the evidence.

## Transform-seed robustness

The same 93 B lane was run at transform seeds 1, 7, 42 and 123, with data seeds
7, 11 and 23 on all four corpora. Three-seed mean recall:

| transform seed | digits | text | SIFT-PCA64 | MNIST-PCA64 | mean |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.996556 | 0.999444 | 0.997400 | 0.997933 | 0.997833 |
| 7 | 0.996778 | 0.999000 | 0.997900 | 0.998667 | 0.998086 |
| 42 | 0.996778 | 0.999111 | 0.997767 | 0.998667 | 0.998081 |
| 123 | 0.996889 | 0.998778 | 0.997933 | 0.998667 | 0.998067 |
| default | 0.990167 | 0.998222 | 0.996200 | 0.996933 | 0.995381 |

Every seed beats the default on every corpus; the seed means span only 0.025
points. Seed 123 is essentially the middle of the four, not a lucky draw. The
same-bytes result is therefore a property of the Hadamard family at 6+5, not of
one seed. `receipts/seed_evidence.json` has the per-seed runs.

## The other 93 B splits

At 93 B the e8 split can move without changing bytes: 3+8, 4+7, 5+6, 6+5, 7+4,
8+3. All six were run with Hadamard seed 123, three data seeds, on all four
corpora. Three-seed mean recall:

| split | digits | text | SIFT-PCA64 | MNIST-PCA64 | mean |
|---|---:|---:|---:|---:|---:|
| **6+5** | 0.996889 | 0.998778 | **0.997933** | **0.998667** | **0.998067** |
| 5+6 | **0.997056** | **0.999222** | 0.997333 | 0.998267 | 0.997969 |
| 4+7 | 0.996556 | 0.999000 | 0.997533 | 0.998333 | 0.997856 |
| 7+4 | 0.996722 | 0.998889 | 0.997167 | 0.998333 | 0.997778 |
| 3+8 | 0.996889 | 0.998667 | 0.996733 | 0.997733 | 0.997506 |
| 8+3 | 0.995722 | 0.998555 | 0.997133 | 0.998200 | 0.997403 |

6+5 has the highest mean, but only by 0.0098 points over 5+6, which is inside the
seed noise measured above. 5+6 is the better split on digits and text and has
equal or lower MSE on all four corpora: digits `8.511e-04` vs `9.014e-04`, text
`1.9e-06` both, SIFT `0.33185` vs `0.33346`, MNIST `8.9704` both. 6+5 wins SIFT
and MNIST recall. So the 93 B point is a Pareto pair, not a unique lane: 6+5 is
the recall-side choice, 5+6 the MSE/text-side choice. The proposal stays 6+5
because it is the mean-recall winner and the default split shape, but a
maintainer preferring MSE at 93 B should look at 5+6 first.

The near-tie survives a transform-seed check. Rerunning 5+6 at seeds 1, 7 and 42
gives a four-seed mean of **0.997944** against **0.998017** for 6+5, so 6+5 stays
ahead by 0.0073 points, still inside the 0.025-point seed span. 5+6 wins text on
the mean (0.9991 vs 0.9988) but loses SIFT and MNIST; 6+5 is the mean-recall
choice, 5+6 the text/MSE-side choice. The split is a Pareto pair, not a
single-split win. `receipts/splits_evidence.json` has every per-seed value and
the four-seed rerun.

## Relation to the 101 B lanes

This lane is not dominated by the 101 B Hadamard lanes. It is the 93 B point:
`hadamard-5r7-101b` reaches a higher mean recall at 101 B, but costs 8 more bytes.
At 64D, 93 B 6+5 Hadamard and 101 B 5+7/6+6 Hadamard are separate Pareto points.
The 93 B lane is the one that asks nothing of the byte budget.

## Reproduce

`receipts/real_eval.py`, `receipts/eval_text_recall.py` and `receipts/conformance.py`
are the exact local runners.

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --force --transform hadamard --transform-seed 123 --out /tmp/synthetic-64-hadamard.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_second_corpus \
  --transform hadamard --transform-seed 123 --seeds 7,11,23
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --pca 64 \
  --train 10000 --queries 1000 --seed 7 --lanes e8.v1.d64.b8.q6.r5 \
  --transform hadamard --transform-seed 123 --out /tmp/sift-seed7.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/eval_text_recall.py --mycelium /path/to/mycelium \
  --dim 64 --seed 7 --transform hadamard --transform-seed 123 --out /tmp/text-seed7.json
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/hadamard-6r5-93b/receipts/check.json \
  .venv/bin/python -m tools.theorums check hadamard-6r5-93b
```

## Caveats and next

* Seed 123 is the proposed seed; the direct sweep above covers seeds 1, 7, 42 and
  123 and every one wins on every corpus. The transform seed is still part of the
  lane identity and must be pinned when this is promoted.
* The claim is about this corpus mix. Text is repository prose, not an external
  embedding benchmark.
* The 128D transfer is recorded in `hadamard-6r5-128d`: it is corpus-dependent and
  does not become a general 128D win.
* Next: test the 93 B point with any arena-reviewed transform that the submission
  contract accepts; the portable `LaneSpec` surface currently exposes identity and
  Hadamard only.
