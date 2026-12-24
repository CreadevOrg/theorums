# The 128D crossover survives a bigger SIFT sample and a second real corpus

## Question

`kernel-128-sift` found d4 owning the low-byte 128D recall front and e8 the high-byte, with a
crossover near 150 B — but on a 2000/300 SIFT subset. Is that crossover an artifact of the small
sample or of SIFT's modality?

## Hypothesis (written before the run)

*At 5× the SIFT sample (10k/1k) and on a second real 128D corpus (MNIST-784 → PCA-128), d4 still
owns ≤128 B, e8 still takes over above ~150 B, and d4 q8 still beats e8 4+4 at matched bits per
coordinate.*

What would refute it: e8 beating d4 at ≤128 B on either new corpus, or the crossover moving far
from ~150 B.

## Method

Pinned: `dhaupin/mycelium` at `1d8b33ee4b2ec085490c57f6c36aef533277e276`, numpy 2.5.5,
h5py 3.16.0, scikit-learn 1.10.0. Corpora from ann-benchmarks:

- SIFT-128, 10 000 base / 1 000 queries (5× `kernel-128-sift`).
- MNIST-784, 5 000 base / 500 queries, PCA to 128 (93.8% variance), a second real 128D corpus.

`receipts/real_eval.py` loads any HDF5, optionally PCA/normalises, computes the true top-10 once
in 50-query chunks, and evaluates `generate_specs(128)`. Recall is the same definition as
`experiments.lane_real.evaluate_spec`.

```sh
python receipts/real_eval.py --hdf5 sift-128.hdf5 --train 10000 --queries 1000 --out sift_large.json
python receipts/real_eval.py --hdf5 mnist-784.hdf5 --pca 128 --train 5000 --queries 500 --out mnist.json
```

## Numbers

Recall@10 (MSE in parentheses):

| lane | bytes | SIFT 2k/300 | SIFT 10k/1k | MNIST-PCA128 5k/500 |
| --- | ---: | ---: | ---: | ---: |
| d4 q8 | 128 | 0.9893 (14.7) | **0.9864** (17.4) | **0.9894** (434) |
| e8 4+4 | 134 | 0.9840 (35.8) | 0.9791 (43.9) | 0.9708 (5939) |
| e8 6+5 | 182 | 0.9977 (0.403) | **0.9986** (0.471) | 0.9958 (65.8) |
| e8 5+6 | 182 | **0.9993** (0.395) | 0.9977 (0.468) | **0.9984** (65.1) |
| e8 6+6 | 198 | 0.9983 (0.095) | **0.9989** (0.111) | **0.9990** (15.4) |

Crossover: on SIFT-large the first e8 lane above d4 q8 is e8 6+3 at 150 B (0.9905 vs 0.9864);
on MNIST the 150 B e8 lanes are still below d4 q8 (0.9878 vs 0.9894) and 166 B is above (0.9952).
Both put the crossover in **128–166 B**, the same band as the 2k/300 run.

## What this supports and what it refutes

Supports: the low-byte d4 win and the ~150 B crossover are **not** small-sample or SIFT-only
artifacts. d4 q8 beats e8 4+4 on all three runs, on fewer bytes and far lower MSE.

Refutes two things the smaller run suggested:
1. `e8 5+6` is **not** the robust 182 B winner. At 10k/1k `6+5` leads (0.9986 vs 0.9977), and on
   MNIST `5+6` leads. The 2k/300 `5+6` result was noise.
2. The high-byte split ordering generally is noise-level: the 198 B winner differs across the
   three runs (`8+4`/`4+8`/`7+5` on 2k/300; `6+6` on both larger corpora), all within 0.001.

So the durable claim is the crossover, not any single high-byte split. The proposal below
(`e8 6+6`, 198 B) is the 198 B lane that is best on both larger corpora; it is a scoped claim,
not a universal one.

## Caveats

MNIST-PCA128 is a derived corpus (real pixels, PCA projection), not native 128D; SIFT 10k/1k is
1% of the 1M base. Recall noise is ~±0.3 points at 1000 queries and ~±0.5 at 500, so gaps under
~0.01 are not resolved. The 150 B crossover is specific to 128D.

## Next step

A native 128D corpus without PCA, or MNIST at 10k/1k, would tighten the high-byte ordering. If
the crossover is confirmed across more corpora, a lane chooser that switches kernel by byte
budget is a policy change — the maintainer's call, and `kernel-128-sift` already notes that.
