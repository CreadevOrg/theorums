# At 64D, Hadamard keeps 85 B within 0.07 points of 93 B on an outlier corpus

## Question

The 85 B lane is a clean-corpus Pareto point: 0.218 points behind 93 B for 8
fewer bytes. Does that trade survive when a few coordinates dominate the
variance? Or does the low-byte lane collapse first?

## Hypothesis (written before the run)

*Hadamard spreads the leading outlier dimensions across blocks, so every lane
degrades gracefully; the 85 B lane stays within 0.2 points of 93 B and still
beats 77 B and 64 B. Identity lanes lose more, and the low-byte lane loses most.*

What would refute it: 85 B falling below 64 B or 77 B, 85 B losing more than 0.2
points to 93 B, or identity beating Hadamard on any lane.

## Method and pins

* Codec repository `dhaupin/mycelium` at
  `02fe1fe97a5ca4a66db5c35f3c77fb668121355b` (code 0.5.1, harness 1), Python
  3.13.15, numpy 2.5.5.
* Corpus: `mycelium.lane_lab.build_corpus(64, 600, clusters=8, seed=33,
  outlier_dims=8, outlier_scale=8.0)`. The first 8 of 64 dimensions are scaled
  8x, so a small number of coordinates carry most of the variance. Corpus hash
  is in `receipts/outlier.json`.
* Split: 450 fit / 150 queries under split seeds 7, 11 and 23.
* Lanes: d4 q8 64 B, e8 4+5 77 B, e8 5+5 85 B, e8 6+5 93 B, e8 5+6 93 B.
* Each lane is evaluated with identity and Hadamard seed 123. Recall@10 is the
  exact top-10 overlap used by `experiments.lane_real.evaluate_spec`.
* Reproducer: `receipts/outlier_eval.py`; unedited output is
  `receipts/outlier.json`. No network.

```sh
PYTHONPATH=/workspace/mycelium python receipts/outlier_eval.py \
  --out receipts/outlier.json
```

## Numbers

Three-seed mean recall@10 on the outlier corpus:

| lane | B | identity | Hadamard | Hadamard gain |
|---|---:|---:|---:|---:|
| d4 q8 | 64 | 0.979778 | 0.992000 | **+1.222 points** |
| e8 4+5 | 77 | 0.989334 | 0.994667 | +0.533 |
| **e8 5+5** | **85** | 0.994444 | **0.998222** | +0.378 |
| e8 6+5 | 93 | 0.997333 | 0.998667 | +0.133 |
| e8 5+6 | 93 | 0.998444 | **0.998889** | +0.045 |

Per-seed Hadamard values for the two interesting lanes:

| lane | seed 7 | seed 11 | seed 23 | mean |
|---|---:|---:|---:|---:|
| e8 5+5, 85 B | 0.999333 | 0.999333 | 0.996000 | 0.998222 |
| e8 6+5, 93 B | 0.998000 | 0.998667 | 0.999333 | 0.998667 |
| e8 5+6, 93 B | 0.999333 | 0.999333 | 0.998000 | 0.998889 |

## Result

Supported. Hadamard improves every lane, and the gain is largest at low bytes:
**+1.22 points** for d4 64 B, **+0.53** for 77 B, **+0.38** for 85 B, and only
**+0.13 / +0.04** for the 93 B lanes. That is the expected behaviour if the
rotation spreads outlier energy across blocks: the lanes with fewer bits per
block have the most to gain.

The 85 B lane reaches **0.998222**:

* **0.0445 points behind** 93 B 6+5 (`0.998667`)
* **0.0667 points behind** 93 B 5+6 (`0.998889`)
* **0.3555 points ahead** of 77 B
* **0.6222 points ahead** of 64 B

The clean-corpus gap between 85 B and 93 B was 0.218 points; on the outlier
corpus it is 0.045-0.067 points. The low-byte trade does not collapse under
contamination; it narrows. The 93 B 5+6 split wins by 0.022 points, which is
inside the seed span, so the 93 B pair is still effectively tied.

## Real heavy-tailed corpus: AG News LSA64

The synthetic fixture is a controlled stress test, not a real distribution. The
real check uses AG News title+description, TF-IDF 1-2 grams, 64D truncated SVD,
L2-normalised, 3,000 fit / 600 queries, split seeds 7/11/23. It has natural
heavy tails rather than injected scale: per split, maximum dimension kurtosis is
**11.15 / 15.34 / 19.56**, top-8 mean kurtosis is **2.71 / 3.54 / 4.43**, and
the top-8 dimensions carry only **19.9 / 19.6 / 19.3%** of variance. So the
outliers are tail events, not a few dominant axes.

| lane | B | identity | Hadamard | Hadamard gain |
|---|---:|---:|---:|---:|
| d4 q8 | 64 | 0.989944 | 0.991445 | +0.150 |
| e8 4+5 | 77 | 0.991945 | 0.994111 | +0.217 |
| **e8 5+5** | **85** | 0.996222 | **0.997222** | +0.100 |
| e8 6+5 | 93 | 0.998333 | **0.999111** | +0.078 |
| e8 5+6 | 93 | 0.998500 | 0.998500 | 0.000 |

Hadamard still improves every lane except 5+6 (flat), but the gains are much
smaller than on the 8x synthetic fixture. The 85 B lane is **0.1889 points
behind 6+5** and **0.1278 behind 5+6**, while **0.3111 ahead of 77 B** and
**0.5777 ahead of 64 B**. That is close to the clean-corpus 0.218-point gap.

So the real-corpus result is narrower than the synthetic one: the low-byte
ordering survives, but the synthetic "gap closes to 0.05 points" effect does
not generalize to real heavy tails. The honest reading is that 85 B is robustly
above 64/77 B, not that it becomes equal to 93 B.

`receipts/real_outlier.json` is the unedited output;
`receipts/real_outlier.py` is the reproducer. No network: AG News is the local
`ag_news_train.csv` file with per-split hashes in the receipt.

## What this changes

* "Stronger" now has two receipts: the 85 B lane is robust to leading outlier
  dimensions on the synthetic stress test, and it stays above 64/77 B on real
  heavy-tailed AG News. The synthetic gap-closing result does not generalize.
* It does not change the frontier: 93 B is still the accuracy choice, 85 B the
  bytes choice. It makes the 85 B case less fragile.
* No default lane, release constant, or collection is changed. The arena report
  for the 85 B proposal still reproduces at 85 B / MSE `4.606300e-04`.

## Caveats

* The synthetic fixture (8 of 64 dimensions scaled 8x, 450/150, three splits)
  and the real text corpus (AG News LSA64, 3,000/600, three splits) are both
  reported. The synthetic gap-closing result is not a general claim about real
  outliers; the real corpus keeps the clean-corpus-sized gap.
* The outlier corpus is small; the 93 B lanes are near the recall ceiling, so
  their headroom is limited and the 85 B gap can only shrink.
* No latency claim here; the controlled 64D latency thread covers that.
