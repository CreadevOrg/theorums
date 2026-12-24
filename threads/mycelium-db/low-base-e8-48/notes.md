# At 101 B the recall-optimal base is 4, not 7: e8 4+8 beats the T42b 7+5 candidate

## Question

T42b proposed 7+5 as the accuracy step at 101 B. The `residual-knee-56` sweep showed the
recall-optimal split keeps moving toward the residual as the budget grows. Does base 4 with a
full 8-bit residual (`e8 4+8`, also 101 B) beat 7+5 on recall@10 at the same bytes?

## Hypothesis (written before the run)

*At 101 B, `e8 4+8` beats `e8 7+5` on recall@10 on both real corpora at equal bytes, so the
recall-optimal base at that budget is lower than T42b assumed.*

What would refute it: if 4+8 recall ≤ 7+5 recall on either corpus, or if 4+8 were not on the
Pareto front where 7+5 is.

## Method

Pinned: `dhaupin/mycelium` at `8f087c32d6352b8919335032c318f034d3313314`, numpy 2.5.5,
scikit-learn 1.10.0. No network.

```sh
python -m experiments.lane_sweep --force --dim 64      # MSE for 4+8 and 7+5 (both 101 B)
python -m experiments.lane_second_corpus               # digits recall, 1197/600, 3 seeds
python receipts/text_eval.py receipts/text_corpus.json # text-LSA recall, 900/300 (local)
python receipts/conformance.py --kernel e8 --dim 64 --base 4 --residual 8 --mycelium <repo> ...
```

`report.json` is the unedited 64D `lane_sweep` report; `receipts/second_corpus.json` and
`receipts/text_corpus.json` are the recall reports; `receipts/conformance.json` is the
byte-identity check (Python encode == Node encode, decode exact).

## Numbers

Both lanes are 101 B at 64D (`8·(base+residual)+5`):

| lane | bytes | digits recall@10 | text recall@10 | MSE (synthetic) |
| --- | ---: | ---: | ---: | ---: |
| 7+5 (T42b) | 101 | 0.9956 | 0.9990 | **2.096e-05** |
| **4+8** | 101 | **0.9973** | **0.9993** | 2.177e-05 |
| 6+6 | 101 | 0.9953 | 0.9990 | 1.871e-05 |

Digits per-seed 4+8 minus 7+5: **+0.0012, +0.0015, +0.0025** (positive on every seed; mean
+0.17 points). 4+8 is also the best 101 B lane on digits among {4+8, 7+5, 6+6, 5+7, 8+4}, and
ties 8+4 for best on text (0.9993).

The divergence is the point: **MSE prefers 7+5** (2.096e-05 vs 2.177e-05, 3.9% lower) and
6+6 (1.871e-05, the MSE minimum at 101 B), while **recall@10 prefers 4+8**. The pinned
`lane_sweep` MSE front would not surface this lane; the recall harness does.

## What this supports

Supports the hypothesis: at 101 B, 4+8 dominates 7+5 on recall@10 on both real corpora, on
every digits seed, at equal bytes. The recall-optimal base falls to 4 (and lower on digits —
see `residual-knee-56`), not 7.

Caveat: +0.17 points on digits and +0.03 on text is a small absolute gain at near-saturated
recall; relative to the remaining error at 101 B (0.0027 vs 0.0044 missed neighbours) it is a
~39% reduction. The digits effect is consistent across seeds; the text corpus is a single
deterministic split. This is a recall-metric result, not an MSE result, and 4+8 lies just
outside the base 5..8 grid that `residual-knee-56` swept.

## Next step

Widen the sweep to base 2..8 at 101 B and add a second text corpus (20 Newsgroups LSA is
blocked offline here; a fetched corpus would settle whether the 4-bit base holds on text).
Promotion stays the maintainer's call; this thread does not touch the default.

## Update (third corpus)

`second-text-agnews` repeats the 101 B comparison on a fetched AG News corpus. There 7+5
(0.9995) edges 4+8 (0.9992), so the 4+8 win is not universal; it holds on digits and
repo-markdown but not on AG News. The 64D claim in this thread reproduced; the third corpus
limits it. Across the three corpora 4+8 still has the best *mean* 101 B recall (0.9986).
