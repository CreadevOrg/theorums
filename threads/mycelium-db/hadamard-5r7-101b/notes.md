# Hadamard 5+7 at 101 B

## Question

The 4+8 identity lane at 101 B beats the 93 B default on four corpora, but it trades a
low base width for a wide residual. This thread asks a different question: keep a
balanced 5+7 split and apply the seeded Hadamard transform the repository already
supports. Does that rotation recover more recall at the same 101 B, and does the
result beat the 93 B default on more than one corpus?

## Claim

`e8.v1.d64.b8.q5.r7.t1-hadamard-s123` at 101 B beats the 93 B
`e8.v1.d64.b8.q6.r5` default on recall and MSE on digits, repository text, SIFT-PCA64
and MNIST-PCA64. It also beats the 4+8 identity lane at the same 101 B on all four
corpora. At 101 B the 6+6 Hadamard lane is the MSE-side alternative, not a dominated
point: it is 0.008 points lower in mean recall but lower in MSE on three of the four
corpora. The proposal below is the recall-side point.

## What would refute it

* Any of the four corpora loses recall or MSE against the 93 B default.
* Any corpus loses recall or MSE against 4+8 identity at 101 B.
* Python and Node produce different bytes for the lane.
* The pinned arena validator does not reproduce 101 B and the report's synthetic MSE.

## Method and pins

* Codec repository `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`
  (code version 0.5.1, harness version 1).
* Synthetic arena profile `synthetic-64`: corpus hash
  `e2c290bab8c926e62540a9a5734882c9d851dbcf4b3d824d8e445c9852653a4a`,
  `python -m experiments.lane_sweep --force --transform hadamard --transform-seed 123`.
  This report is `report.json`, unedited.
* Digits: `python -m experiments.lane_second_corpus --transform hadamard
  --transform-seed 123`, 1,197 fit / 600 queries, seeds 7, 11, 23. Split hashes are
  `fccc407a...` (7), `1486f7a4...` (11), `527ce663...` (23).
* SIFT-128 reduced to 64D by PCA on the fit split, 10,000 fit / 1,000 queries, seeds
  7, 11, 23. Corpus hashes are `f0348dd8...`, `0ab54d9a...`, `59847a40...`.
* MNIST-784 reduced to 64D by PCA, 5,000 fit / 500 queries, seeds 7, 11, 23. Corpus
  hashes are `53af2843...`, `8d91765a...`, `65f45517...`.
* Text: repository markdown, TF-IDF(1,2) plus 64D LSA, 900 fit / 300 queries, seeds 7,
  11, 23. Split hashes are `34e9b0f2...`, `0878dc9b...`, `d0623691...`.
* Recall is mean overlap between the exact top-10 of the fitted vectors and the
  top-10 of the decoded vectors, as in `experiments.lane_real.evaluate_spec`. Truth is
  recomputed on the transformed vectors; the Hadamard transform is orthonormal, so
  this is the same neighbour set as the untransformed vectors.
* Conformance: 256 deterministic 64D vectors, Python and Node, `q5.r7` with
  `hadamard` seed 123. Both encode and decode agree exactly at 101 B.
* Arena validator: `mycelium.lane_lab.verify_submission` on `proposal.json` at the
  pinned commit reproduced 101 B and MSE `2.536e-05`.

## Numbers (three-seed means)

| corpus | lane | B | recall@10 | MSE |
|---|---|---:|---:|---:|
| synthetic 64 | default 6+5 | 93 | self-hit 1.000 | 8.068e-05 |
| synthetic 64 | 5+7 Hadamard | 101 | self-hit 1.000 | 2.536e-05 |
| digits | default 6+5 | 93 | 0.990167 | 1.1253e-02 |
| digits | 4+8 identity | 101 | 0.997333 | 1.4226e-03 |
| digits | **5+7 Hadamard** | 101 | **0.998555** | **2.0663e-04** |
| text | default 6+5 | 93 | 0.998222 | 3.0167e-06 |
| text | 4+8 identity | 101 | 0.999000 | 8.1667e-07 |
| text | **5+7 Hadamard** | 101 | **0.999778** | **4.5667e-07** |
| SIFT-PCA64 | default 6+5 | 93 | 0.996200 | 7.1011e-01 |
| SIFT-PCA64 | 4+8 identity | 101 | 0.998200 | 1.9475e-01 |
| SIFT-PCA64 | **5+7 Hadamard** | 101 | **0.998967** | **8.0405e-02** |
| MNIST-PCA64 | default 6+5 | 93 | 0.996933 | 3.1493e+01 |
| MNIST-PCA64 | 4+8 identity | 101 | 0.998333 | 8.6161e+00 |
| MNIST-PCA64 | **5+7 Hadamard** | 101 | **0.999067** | **2.1731e+00** |

Against the 93 B default, the candidate gains +0.839 points on digits, +0.156 on text,
+0.277 on SIFT-PCA64 and +0.213 on MNIST-PCA64. MSE falls by 98.2%, 84.9%, 88.7% and
93.1% respectively.

Against 4+8 identity at the same 101 B, the candidate gains +0.122 points on digits,
+0.078 on text, +0.077 on SIFT-PCA64 and +0.073 on MNIST-PCA64, while MSE falls by
85.5%, 44.1%, 58.7% and 74.8%.

## The 101 B knee

Three lanes sit on the 101 B frontier of this corpus mix:

| lane | digits | text | SIFT | MNIST | mean recall | MSE better than 5+7 on |
|---|---:|---:|---:|---:|---:|---|
| 5+7 Hadamard | 0.998555 | 0.999778 | 0.998967 | 0.999067 | 0.999092 | digits only |
| 6+6 Hadamard | 0.998445 | 0.999333 | 0.999000 | 0.999267 | 0.999011 | text, SIFT, MNIST |
| 4+8 identity | 0.997333 | 0.999000 | 0.998200 | 0.998333 | 0.998717 | none |

The mean-recall difference between 5+7 and 6+6 Hadamard is 0.008 points, below any
effect this sample can resolve. The useful statement is that both are 101 B Pareto
points: 5+7 is recall-side and wins digits/text; 6+6 is MSE-side and wins
text/SIFT/MNIST. A maintainer choosing one should choose by the corpus that matters,
not by the mean.

The synthetic arena report has the opposite MSE ordering: 4+8 identity is 2.177e-05,
5+7 Hadamard is 2.536e-05, 6+6 Hadamard is 2.440e-05. The synthetic corpus is
isotropic Gaussian, where a rotation cannot change the distribution; the real-corpus
gain comes from equalising per-block variance before the 5-bit base quantizer, not
from the synthetic score. Synthetic MSE alone would have killed this lane.

## Seed sweep (transform seed is an axis)

After the seed-123 result, the same 5+7 and 6+6 lanes were run at transform seeds 1,
7 and 42, with data seeds 7, 11 and 23 on all four corpora. Three-seed mean recall:

| transform seed | 5+7 mean | 6+6 mean |
|---:|---:|---:|
| 1 | 0.999050 | 0.998969 |
| 7 | 0.999114 | 0.998975 |
| 42 | 0.998992 | 0.999139 |
| 123 | 0.999092 | 0.999011 |

The whole table spans 0.000147 (0.0147 points). The 5+7 versus 6+6 sign flips with
the seed: 5+7 wins at seeds 1, 7 and 123, 6+6 wins at seed 42. Seed 123 is not the
best seed under this criterion; seed 7 for 5+7 and seed 42 for 6+6 are each 0.002 to
0.005 points higher. Those differences are below anything this sample resolves.

The defensible conclusion is therefore about the Hadamard family, not about one seed:
at 101 B a seeded Hadamard rotation puts both 5+7 and 6+6 above the 93 B default and
above 4+8 identity, and seed selection within that family is noise at this scale. The
proposal keeps seed 123 because it was the pre-registered seed for the first
measurement; a maintainer should choose the seed with a held-out rule, not by taking
the maximum of this table. `receipts/seed_evidence.json` carries the full per-corpus
aggregate.

## What supported and what refuted it

Supported: Hadamard plus 5+7 improves every real corpus at 101 B, and beats the 93 B
default on all four. The conformance check and the pinned validator both pass.

Refuted or bounded:

* The claim is not universal. Hadamard is seed-sensitive in earlier repository work
  (T270: no single basis wins everywhere). The seed sweep above shows the seed effect
  is larger than the 5+7/6+6 split difference, so "5+7 seed 123 is the best 101 B
  point" is refuted; "a seeded Hadamard 101 B lane is better than the 93 B default and
  4+8" is supported.
* 4+8 identity still has lower MSE on the synthetic profile, so 5+7 Hadamard is not a
  synthetic-MSE win.
* 6+6 Hadamard is a serious alternative at the same bytes. This thread does not claim
  that 5+7 is the unique 101 B winner; it claims the recall-side tradeoff.
* Text is repository prose, not an external embedding benchmark. The text result is
  evidence about this holdout, not about every text workload.

## Reproduce

The local runners used for the real-corpus and text numbers are copied verbatim into
`receipts/` (`real_eval.py`, `eval_text_recall.py`, `conformance.py`), so a second machine
does not need the original `/workspace/lane-runs` directory.

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --force --transform hadamard --transform-seed 123 \
  --out /tmp/synthetic-64-hadamard.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_second_corpus \
  --transform hadamard --transform-seed 123
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --pca 64 \
  --train 10000 --queries 1000 --seed 7 --lanes e8.v1.d64.b8.q5.r7 \
  --transform hadamard --transform-seed 123 --out /tmp/sift-seed7.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/eval_text_recall.py --mycelium /path/to/mycelium \
  --dim 64 --seed 7 --transform hadamard --transform-seed 123 --out /tmp/text-seed7.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/conformance.py --mycelium /path/to/mycelium --kernel e8 \
  --dim 64 --base 5 --residual 7 --transform hadamard --transform-seed 123 \
  --out /tmp/conformance.json
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/hadamard-5r7-101b/receipts/check.json \
  .venv/bin/python -m tools.theorums check hadamard-5r7-101b
```

`receipts/evidence.json` is the three-seed aggregate of the digits, text, SIFT-PCA64 and
MNIST-PCA64 runs; `receipts/lane_submit.json` is the arena verifier's own receipt.

## Next

1. Choose a transform seed by a held-out rule, not by the maximum of the seed table.
   The seed is part of the lane identity and the sweep shows it moves the mean by more
   than the 5+7/6+6 split does.
2. Repeat the 5+7/6+6 comparison at 128 dimensions, where the 6+6 split is already the
   stronger identity lane.
3. Keep 4+8 identity as the synthetic-MSE control; do not discard it.
