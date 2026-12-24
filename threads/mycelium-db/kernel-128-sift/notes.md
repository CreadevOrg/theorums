# Real SIFT-128: d4 owns the low-byte front, e8 the high-byte

## Question

`kernel-d4-vs-e8` was abandoned at 64D and left the 128D recall question open because no real
128D corpus was available offline. Fetch SIFT-128 (ann-benchmarks) and answer it: at 128D on
real image descriptors, does d4 or e8 win recall@10 at matched bytes?

## Hypothesis (written before the run)

*At matched bytes per code, d4 beats e8 on recall@10 at 128D on real SIFT data, the same way it
beats e8 at 64D at equal bits per coordinate.*

What would refute it: an e8 lane at ≤ d4's bytes with higher recall across the front.

## Method

Pinned: `dhaupin/mycelium` at `1d8b33ee4b2ec085490c57f6c36aef533277e276`, numpy 2.5.5,
h5py 3.16.0. Corpus: `sift-128-euclidean.hdf5` from ann-benchmarks (1M base, 10k queries,
128D, L2). A deterministic subset of 2000 base / 300 queries (seed 7) keeps the brute-force
truth in memory; truth is computed once in 50-query chunks and reused for every lane.

```sh
python receipts/sift_eval.py --train 2000 --queries 300 --out sift.json
```

`report.json` is the unedited 128D `lane_sweep` report (synthetic, for the proposal validator);
`receipts/sift_corpus.json` is the real recall report; `receipts/conformance*.json` are the
byte-identity checks.

## Numbers

Equal **8 bits per coordinate** (d4 packs 4 coordinates, residual e8 packs 8):

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| **d4 q8** | 128 | **0.9893** | **14.67** |
| e8 4+4 | 134 | 0.9840 | 35.83 |

d4 wins on **fewer** bytes. At matched ~134 B the best e8 lane (5+3, 0.9870) is still below d4
q8 (0.9893). d4 also owns the whole low-byte region: the recall front is d4 q2..q8 followed by
e8 5+4, 6+4, 5+6, 6+7, 6+8.

Above ~150 B e8 takes over: at 182 B **e8 5+6 = 0.9993** (best at that width), and at 198 B
e8 4+8 / 7+5 / 8+4 = 0.9993. So the kernel has a **crossover**: d4 below ~128 B, e8 above
~150 B.

## What this supports and what it refutes

Supports the hypothesis at low bytes: d4 beats e8 at matched bytes at 128D real, consistent
with the 64D equal-bits/coordinate result.

Refutes any universal statement in either direction: e8 does not dominate d4 at 128D (the
open question from `kernel-d4-vs-e8`), and d4 does not dominate e8 at high bytes. The kernel is
a byte-budget tradeoff, not a free step.

## Caveats

2000 base / 300 queries is a small subset of SIFT (1M/10k); recall noise at 300 queries is
~±0.5 points, so differences under ~0.01 are not resolved. SIFT is uint8 L2 image descriptors,
one modality; the crossover byte (~150 B) is specific to this data and 128D. A larger subset
(10k/1k) would tighten the crossover, at 25× the brute-force cost.

## Next step

Fetch a second real 128D corpus (e.g. GIST or a different ann-benchmarks set) and locate the
crossover byte per corpus. If the crossover is stable, a lane chooser could switch kernel by
byte budget; that is a policy change, and the maintainer's call.

## Update (5x SIFT and MNIST-PCA128)

`kernel-crossover-robust` repeats this at 5× the SIFT sample and on MNIST-784 → PCA-128. The
crossover holds (d4 q8 0.9864 vs e8 4+4 0.9791 on SIFT 10k/1k; 0.9894 vs 0.9708 on MNIST), and
d4 still owns ≤128 B. One result here was noise: `5+6` led 182 B on the 2k/300 subset, but `6+5`
leads at 10k/1k, so the high-byte split ordering is not robust — only the crossover is.
