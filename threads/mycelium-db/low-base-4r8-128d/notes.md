# Does the low-base 4+8 split transfer to 128D?

Status: abandoned. 4+8 does beat the 182 B default, but 6+6 at the same 198 B beats
4+8 on both 128D corpora and on the fixed-128 synthetic profile. Low-base is a 64D
effect, not a 128D frontier move.

## Question

At 64D and 101 B, `e8 4+8` beats the 93 B `6+5` default on four corpora. At 128D the default
is `e8 6+5` (182 B) and the earlier `5+6` at the same 182 B was not a stable winner. Does the
low-base, residual-heavy split transfer to 128D, or is it a 64D effect?

## Hypothesis

*At 128D, `e8 4+8` (198 B) beats the 182 B `e8 6+5` default on recall@10 and MSE on
SIFT-128 native and MNIST-784 reduced to 128D by PCA.*

What would refute it: 4+8 at or below 6+5 recall on either 128D corpus, 4+8 MSE above 6+5,
or a per-seed result with the wrong sign.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, h5py 3.16.0. No network.

- SIFT-128 native, 10,000 train / 1,000 queries, seeds 7/11/23.
- MNIST-784 -> PCA-128, 5,000 / 500, seeds 7/11/23.
- Lanes: 6+5 default, 5+6, 6+6, 7+5, 4+8, 5+7, 8+4. Full 56-lane seed-7 reports for the
  real corpora; selected 3-seed runs for the split comparison.

## Numbers (three-seed means)

| corpus | lane | B | recall@10 | MSE |
|---|---|---:|---:|---:|
| SIFT-128 | default 6+5 | 182 | 0.997900 | 0.456909 |
| SIFT-128 | 4+8 | 198 | 0.998500 | 0.129954 |
| SIFT-128 | 6+6 | 198 | **0.999033** | **0.107601** |
| MNIST-PCA128 | default 6+5 | 182 | 0.996733 | 63.3512 |
| MNIST-PCA128 | 4+8 | 198 | 0.998467 | 17.3914 |
| MNIST-PCA128 | 6+6 | 198 | **0.998667** | **14.8496** |
| fixed-128 synthetic | default 6+5 | 182 | self-hit 1.000 | 4.554e-05 |
| fixed-128 synthetic | 4+8 | 198 | self-hit 1.000 | 1.352e-05 |
| fixed-128 synthetic | 6+6 | 198 | self-hit 1.000 | **1.106e-05** |

4+8 beats the 182 B default by +0.060 points on SIFT-128 and +0.173 points on
MNIST-PCA128, while cutting MSE by 71.6% and 72.5%. That part of the hypothesis is
supported.

4+8 does not survive the matched-byte control. 6+6 at 198 B beats it by +0.053 points
on SIFT-128 and +0.020 points on MNIST-PCA128, with 17.2% and 14.6% lower MSE. On the
fixed-128 synthetic profile 6+6 also has lower MSE, 1.106e-05 against 1.352e-05. The
6+6 lane is already recorded as the 198 B winner in `kernel-crossover-robust`.

Per-seed 4+8 recall on SIFT-128 is 0.9985, 0.9982 and 0.9988; on MNIST-PCA128 it is
0.9990, 0.9978 and 0.9986. The 6+6 comparison has the same sign on both corpora and
all three means; no seed reverses the ordering.

## What would have to be true

For 4+8 to be the 128D candidate, the low-base split would have to buy more than the
balanced 6+6 split at the same 198 B. It does not: the per-block 4-bit base is too
coarse at 128D, and the extra residual bits do not recover the loss. A future lane
with a learned per-block base scale, or a different residual grouping, would have to
show that 4+8 becomes competitive at 128D; this data does not.

## Reproduce

`report.json` is the unedited fixed-128 harness report for the 198 B comparison corpus;
the 4+8 row itself is in `receipts/evidence.json` and in the score cache used by the
harness. The real-corpus runner is copied to `receipts/real_eval.py`.

```sh
cd /path/to/mycelium
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python -m experiments.lane_sweep \
  --profile fixed-128 --force --out /tmp/fixed-128.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/sift-128.hdf5 --train 10000 \
  --queries 1000 --seed 7 --lanes e8.v1.d128.b8.q4.r8,e8.v1.d128.b8.q6.r6 \
  --out /tmp/sift128-seed7.json
PYTHONPATH=/path/to/pylibs:/path/to/mycelium .venv/bin/python \
  /path/to/thread/receipts/real_eval.py --hdf5 /path/to/mnist-784.hdf5 --pca 128 \
  --train 5000 --queries 500 --seed 7 --lanes e8.v1.d128.b8.q4.r8,e8.v1.d128.b8.q6.r6 \
  --out /tmp/mnist128-seed7.json
cd /path/to/theorums
MYCELIUM_REPO=/path/to/mycelium THEORUMS_RECEIPT=threads/mycelium-db/low-base-4r8-128d/receipts/check.json \
  .venv/bin/python -m tools.theorums check low-base-4r8-128d
```

## Status

Abandoned as a 128D candidate. It is kept as a boundary result: the 64D 4+8 win does
not transfer to the 128D frontier, and 6+6 is the point to beat there. The proposal
and the arena receipt are still included so the number can be rechecked, not because
promotion is proposed.
