# Refuted: e8 does not dominate d4 at matched bytes at 64D or 128D

## Question

The repository's `labs/THEOREMS.md` leaves open whether an 8D E8 product quantizer dominates a
4D D4 quantizer at equal bits on real embeddings. This is the only axis that could move the
lane frontier by a step rather than a point. Compare the kernels at 64D and 128D with matched
bytes per code, holding fit, packing, and search at the default.

## Hypothesis

*At matched bytes per code, `e8` beats `d4` on reconstruction MSE and on recall@10 at both 64D
and 128D, so a kernel swap is a free frontier step.*

What would refute it: any matched-byte point where d4 has lower MSE or lower recall on both
corpora, or a split verdict that depends on the corpus.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, Node 24.22.3. No network.

```sh
python -m experiments.lane_sweep --force --out baseline-64.json
python -m experiments.lane_sweep --force --dim 128 --out baseline-128.json
python -m experiments.lane_second_corpus               # digits 1197/600, seeds 7/11/23
python receipts/text_eval.py --dim 64  --out text-64.json
python receipts/text_eval.py --dim 128 --out text-128.json
python receipts/conformance.py --kernel d4 --dim 64  --base 8 --residual 0 ...
python receipts/conformance.py --kernel e8 --dim 64  --base 4 --residual 4 ...
```

`report.json` is the unedited 64D `lane_sweep` output; `receipts/lane_sweep_128.json` is the
unedited 128D output. The 64D and 128D text reports are raw harness output. The comparison at
"8 bits per coordinate" is the fair one: d4 packs 4 coordinates into a block and e8 packs 8,
so e8 costs 5 B more at 64D and 6 B more at 128D for the same bits/coordinate.

## Numbers

### Equal 8 bits per coordinate

| dim | lane | bytes | synthetic MSE | digits recall@10 | text recall@10 |
| --- | --- | ---: | ---: | ---: | ---: |
| 64 | **d4 q8** | 64 | **3.012e-03** | **0.960889** | **0.994667** |
| 64 | e8 4+4 | 69 | 7.181e-03 | 0.945944 | 0.990333 |
| 128 | **d4 q8** | 128 | **6.320e-03** | – | **0.994667** |
| 128 | e8 4+4 | 134 | 1.826e-02 | – | 0.991000 |

d4 wins synthetic MSE by 2.4x at 64D and 2.9x at 128D, on fewer bytes, and wins recall on both
64D corpora (digits +1.49 points on three seeds; text +0.43 points). At 128D text d4 also wins
(+0.37 points), and its MSE is 4.6x lower.

### The low-byte crossover

The verdict is not "d4 is always better":

| lane | bytes | synthetic MSE | digits recall@10 | text recall@10 |
| --- | ---: | ---: | ---: | ---: |
| d4 q8 | 64 | 3.012e-03 | 0.960889 | **0.994667** |
| e8 2+5 | 61 | 7.849e-02 | **0.969333** | 0.974667 |

e8 with a 2-bit base wins digits recall at 61 B while losing MSE by 26x and losing text recall.
So the kernel winner depends on the corpus and the byte budget.

Packing and parity are not sweepable axes on this pin: `LaneSpec` supports only
`little-endian-contiguous` packing and `per-block-center-scale` fit, and parity is a property of
the codec, not a data field. There is no data-only packing or parity candidate. The
Python/Node conformance receipts (same bytes, exact decode) are the parity check instead.

## What this refutes, and what would have to be true

Refuted: "e8 dominates d4 at matched bytes." At equal bits/coordinate d4 has lower MSE and
higher recall at both dimensions, on both corpora. The low-byte e8 win is a digits-only
exception, not a universal ordering.

For the hypothesis to hold, an e8 lane would have to beat d4 at no more bytes on both MSE and
recall on both corpora. No such lane exists in the 56-lane grid. The useful positive statement
is narrower: e8 takes over at high byte budgets (the 128D crossover is near 150 B in prior
work), while d4 owns the low-byte end.

Limits: the 128D recall evidence is repo-markdown text-LSA, not SIFT; digits is 64D. A native
128D real corpus would tighten the claim, but it would have to overturn both the MSE and recall
results on two corpora to rescue the hypothesis.

## Status and next step

`abandoned`: the dominance hypothesis is refuted; the thread records the negative result and
the scoped crossover. This thread changes no default lane, release constant, or collection.

Next: test the crossover on a native 128D corpus (SIFT or MNIST-PCA) and, if it holds, consider
a workload-aware kernel choice as a policy change. That choice is the maintainer's call.
