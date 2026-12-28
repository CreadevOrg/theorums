# Does the 93 B 4+7 win survive real 64D corpora? No.

## Question

`residual-4r7-93b` found that at 93 B, `e8 4+7` beats the `6+5` default on recall@10 on
sklearn digits and repo-markdown text. Both are easy or derived corpora: digits are small
handwritten images, and the text vectors are LSA projections of this repository's markdown.
Does the same split win on real, high-dimensional vectors reduced to 64D?

## Hypothesis

*At 93 B and 64D, `e8 4+7` beats `e8 6+5` on recall@10 on SIFT-128 reduced to 64D by PCA and
on MNIST-784 reduced to 64D by PCA, at equal bytes.*

What would refute it: `4+7` recall at or below `6+5` on either real corpus, or a per-seed
result with the wrong sign.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, h5py 3.16.0. No network; the HDF5 files
were already in `/workspace/data` from prior real-corpus work.

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/real_eval.py \
  --hdf5 /workspace/data/sift-128.hdf5 --pca 64 --train 10000 --queries 1000 \
  --seed 7 --out receipts/sift_pca64_full.json     # no --lanes: all 56 lanes
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/real_eval.py \
  --hdf5 /workspace/data/mnist-784.hdf5 --pca 64 --train 5000 --queries 500 \
  --seed 7 --out receipts/mnist_pca64_full.json
```

The selected-lane 3-seed runs are `receipts/real_evidence.json`; they include `6+5`, `5+6`,
`3+8`, `4+7`, `4+8`, `6+6`, `7+5`, and `d4 q8`. `report.json` is the unedited synthetic
`lane_sweep` output, used for the arena proposal check. Real-corpus recall is exact top-10
overlap on the PCA-transformed vectors, the same definition as
`experiments.lane_real.evaluate_spec`.

## Numbers

Real 64D recall@10, mean over seeds 7/11/23:

| corpus | 6+5 (93 B) | 4+7 (93 B) | delta | 4+7 MSE vs 6+5 |
|---|---:|---:|---:|---:|
| SIFT-PCA64 | **0.996200** | 0.996100 | **-0.010 points** | +11.4% |
| MNIST-PCA64 | **0.996933** | 0.996933 | **0.000 points** | +11.2% |

Per-seed deltas (4+7 minus 6+5):

| corpus | seed 7 | seed 11 | seed 23 | signs |
|---|---:|---:|---:|---|
| SIFT-PCA64 | +0.100 | -0.030 | -0.100 | 1 positive, 2 negative |
| MNIST-PCA64 | +0.100 | -0.040 | -0.060 | 1 positive, 2 negative |

On digits the candidate still wins (+0.422 points over three seeds), and on repo text seed 7
it wins +0.100. Those two do not transfer: on the real corpora the mean effect is zero or
slightly negative, the sign flips across seeds, and MSE is about 11% higher at the same 93 B.

The full 56-lane seed-7 SIFT report also shows the same 93 B ordering: `6+5` 0.9953,
`5+6` 0.9951, `4+7` 0.9963. The 4+7 edge on that seed is 0.1 point, within the query noise,
and it is not repeated on seeds 11 and 23.

### Latency tie-break

A dedicated pinned run (`taskset -c 0`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`) over
10,000 vectors, 200 queries, 9 repetitions, in both lane orders:

| lane | bytes | encode median | decode median | search median |
|---|---:|---:|---:|---:|
| 6+5 | 93 | 1263.5 ms | 363.9 ms | 169.0 ms |
| 4+7 | 93 | 1255.3 ms | **321.3 ms** | 168.2 ms |

Latency does not separate them in the expected direction: encode and search are within 1%,
and 4+7 decode is about 11% faster in both orderings. That is a small implementation-level
difference, not a reason to prefer either lane for recall. The two receipts are
`receipts/latency_93b.json` and `receipts/latency_93b_reversed.json`.

## What refuted it

The hypothesis needed 4+7 to beat 6+5 on real 64D data. It did not: SIFT is -0.010 points and
MNIST is exactly tied on the three-seed mean, with negative signs on two of three seeds and
higher MSE on both. The digits/text result was specific to those corpora, not a general
property of the 4+7 split.

What would have to be true for 4+7 to be the same-byte winner: real 64D nearest-neighbour
geometry would need the same low-base advantage as digits and LSA text. It does not, so the
candidate is not promoted on this evidence.

## Status

`abandoned`. The negative is the result: the 93 B 4+7 win is corpus-specific. The data-only
proposal still reproduces at 93 B / MSE 8.901e-05 (`receipts/check.json`,
`receipts/lane_submit.json`), but that is not evidence that it should replace the default.
At 101 B, 4+8, 7+5 and 6+6 are the better cross-corpus candidates; see
`low-base-4r8-101b`.
