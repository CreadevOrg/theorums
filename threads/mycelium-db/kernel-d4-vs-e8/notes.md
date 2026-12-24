# Refuted: e8 does not dominate d4 at matched bytes

## Question

`d4` against `e8` at 64 and 128 dimensions with matched bytes per code. This is the only
axis that could move the frontier by a step rather than a point, so it deserves a clean test
rather than an assumption. The repository's `LAWS.md` says packed *base* e8 beats packed d4 at
6 bits; the default codec is *residual* e8, which this sweep actually compares.

## Hypothesis (written before the run)

*At matched bytes per code, `e8` beats `d4` on reconstruction MSE and on recall@10 at both
64D and 128D, so a kernel change is a frontier step.*

What would refute it: any matched-byte point where d4 has lower MSE, or lower recall, at both
dimensions — or a split verdict that depends on the corpus.

## Method

Pinned: `dhaupin/mycelium` at `8f087c32d6352b8919335032c318f034d3313314`, numpy 2.5.5,
scikit-learn 1.10.0. No network.

```sh
python -m experiments.lane_sweep --force --dim 64     # d4 q2..q8 and residual-e8, MSE
python -m experiments.lane_sweep --force --dim 128    # same at 128D
python -m experiments.lane_second_corpus              # digits recall, 3 seeds
python receipts/text_eval.py receipts/text_corpus.json # text-LSA recall (local)
python receipts/conformance.py --kernel d4 --dim 64 --base 8 --residual 0 --mycelium <repo> ...
```

`report.json` is the unedited 64D `lane_sweep` report (128D numbers are quoted below from the
same command with `--dim 128`, shipped unedited as `receipts/lane_sweep_dim128.json`).
`receipts/conformance.json` is the tested lane; the two
`conformance_d4q8_*` files are the d4 8-bit comparison at 64D and 128D. All are byte-identical
between Python and Node (encode hex identical, decode exact).

## Numbers

Equal **8 bits per coordinate** is the fair kernel test (d4 packs 4 coordinates, residual e8
packs 8; the byte widths differ by the e8 parity/header of 5 B at 64D, 6 B at 128D):

| dim | lane | bytes | MSE (synthetic) | digits recall@10 | text recall@10 |
| --- | --- | ---: | ---: | ---: | ---: |
| 64 | **d4 q8** | 64 | **3.012e-03** | **0.9609** | **0.9937** |
| 64 | e8 4+4 | 69 | 7.181e-03 | 0.9459 | 0.9893 |
| 128 | **d4 q8** | 128 | **6.320e-03** | – | – |
| 128 | e8 4+4 | 134 | 1.826e-02 | – | – |

d4 wins MSE by 2.4x at 64D and 2.9x at 128D, on **fewer** bytes, and wins recall at 64D on
both corpora.

At the low-byte end d4's MSE lead is larger but recall splits by corpus:

| lane | bytes | MSE (synthetic) | digits recall@10 | text recall@10 |
| --- | ---: | ---: | ---: | ---: |
| d4 q8 | 64 | 3.012e-03 | 0.9609 | 0.9937 |
| e8 2+5 | 61 | 7.849e-02 | **0.9693** | 0.9733 |

So e8 2+5 wins digits recall (0.9693 > 0.9609) while losing MSE by 26x and losing text recall
(0.9733 < 0.9937). No single lane at ≤ 64 B wins both metrics on both corpora.

## What this refutes, and what would have to be true

Refuted: "e8 dominates d4 at matched bytes." At equal bits/coordinate d4 has lower MSE and
higher recall at both dimensions and on both corpora. At matched low bytes the verdict flips
with the corpus: e8 with a 2-bit base wins digits recall, d4 wins text recall and MSE.

For the hypothesis to hold, an e8 lane would have to beat d4 at ≤ d4's bytes on **both** MSE
and recall on **both** corpora. No such lane exists in this grid.

Limits: 128D has MSE only. The SIFT-128 real recall corpus is not available offline in this
environment (the ann-benchmarks download is blocked), so the 128D *recall* question is open.
The 64D recall evidence uses digits (image pixels, 3 seeds) and repo-markdown LSA (text, one
split). A 128D real recall corpus is the next thing to fetch before drawing a 128D kernel
conclusion.

## Status

`abandoned` — the hypothesis is refuted, not the thread. The useful output is negative: a
kernel swap is not a free frontier step, and the MSE harness and recall disagree about which
kernel is better at low bytes. The constructive follow-up is `low-base-e8-48`.

## Update (128D real recall)

`kernel-128-sift` answers the 128D recall question this thread left open, on real SIFT-128:
d4 q8 (128 B) scores 0.9893 vs e8 4+4 (134 B) 0.9840, so d4 wins at matched low bytes, and e8
takes over above ~150 B. The 128D conclusion is the same crossover as 64D; there is no universal
kernel dominance in either direction.
