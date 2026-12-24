# The residual/base knee: at 93 B the extra bit belongs in the residual (5+6, not 6+5)

## Question

Sweep `residual_bits` 4..7 against `base_bits` 5..8 at 64D and 128D, holding kernel, fit,
packing and search at the default, and report the Pareto knee rather than one winner. The
default is 6+5. The T42b candidate is 7+5 (one more *base* bit). Which bit actually buys
recall at a fixed byte budget?

## Hypothesis (written before the run)

*At a fixed byte budget the recall-optimal split puts the marginal bit in the residual, so
`e8 5+6` beats `e8 6+5` on recall@10 at the same 93 B, and `e8 6+6` beats `e8 7+5` on MSE at
the same 101 B.*

What would refute it: if 6+5 had recall ≥ 5+6 on both real corpora, or if 7+5 stayed on the
Pareto front at either dimension.

## Method

Pinned: `dhaupin/mycelium` at `8f087c32d6352b8919335032c318f034d3313314`, numpy 2.5.5,
scikit-learn 1.10.0. No network.

```sh
python -m experiments.lane_sweep --force --dim 64     # synthetic MSE front, 64D
python -m experiments.lane_sweep --force --dim 128    # synthetic MSE front, 128D
python -m experiments.lane_second_corpus              # digits recall, 1197/600, 3 seeds
python receipts/text_eval.py receipts/text_corpus.json # text-LSA recall, 900/300 (local)
```

`report.json` is the unedited 64D `lane_sweep` report. `receipts/lane_sweep_dim128.json`
is the unedited 128D report. `receipts/second_corpus.json` is the
digits report; `receipts/text_corpus.json` is the text-LSA report; `receipts/text_eval.py` is
the (unmodified-import) script that produced it. `lane_sweep` writes fixed paths in
`labs/data`, so restore the checkout afterwards; the thread keeps its own copies.

## Numbers

Bytes are `8·(base+residual)+5` at 64D and `16·(base+residual)+6` at 128D, so a bit costs 8 B
or 16 B. At **101 B (64D)** the grid gives:

| lane | MSE (synthetic) | on front? |
| --- | ---: | --- |
| 5+7 | 1.991e-05 | no |
| **6+6** | **1.871e-05** | **yes** |
| 7+5 (T42b) | 2.096e-05 | **no** |
| 8+4 | 2.177e-05 | no |

7+5 is **off the Pareto front at both 64D and 128D**: at 128D the same 198 B group is
5+7 4.897e-05, **6+6 4.546e-05**, 7+5 4.659e-05, 8+4 5.717e-05. The T42b candidate is
MSE-dominated by 6+6 at equal bytes.

At the default's **93 B (64D)** the MSE order flips back to the default, and recall does not:

| lane | bytes | MSE (synthetic) | digits recall@10 | text recall@10 |
| --- | ---: | ---: | ---: | ---: |
| **5+6** | 93 | 8.158e-05 | **0.9913** | **0.9997** |
| 6+5 (default) | 93 | **8.068e-05** | 0.9902 | 0.9987 |
| 7+4 | 93 | 9.557e-05 | 0.9892 | – |
| 8+3 | 93 | 1.1927e-04 | 0.9880 | – |

Digits per-seed 5+6 minus 6+5: **+0.0013, 0.0, +0.0020** (never worse). Text is one split
(no seed) but agrees: 0.9997 vs 0.9987.

## What this supports and what it refutes

Supports the hypothesis on the recall metric: at the default's own 93 B, **5+6 dominates 6+5
on recall@10 on both real corpora**, and the T42b 7+5 lane is off the Pareto front. The knee
on the recall axis is the residual bit.

Refutes the idea that the MSE harness alone is enough: **MSE ranks 6+5 above 5+6** at 93 B
(8.068e-05 vs 8.158e-05, 1.1% lower), and ranks 6+6 above 7+5 at 101 B. So the pinned
`lane_sweep` MSE front would keep 6+5 and would prefer 6+6 over 7+5; the *recall* front
prefers 5+6 at 93 B. Metric and harness disagree, and the job's metric is recall@10.

Caveat: the recall gains are small (+0.11 points on digits, +0.10 on text) because recall is
near saturation at 93 B; relative to the remaining error it is a ~10% reduction. The digits
effect is consistent across all three seeds; the text corpus is a single deterministic split.

## Next step

The recall-optimal base keeps falling as the budget grows: `low-base-e8-48` tests base 4 at
101 B. The 5..8 grid boundary is where the interesting base lives; a wider base 2..8 sweep is
the obvious follow-up.

## Update (third corpus)

`wide-base-3corpora` widens the base to 2..8 and adds a fetched AG News corpus. On text the
5+6 ≥ 6+5 result holds on AG News too (0.9985 vs 0.9983), but on digits the low-base 3+8 wins
at 93 B, so 5+6 is the text-optimal split, not a universal one. The claim in this thread is
unchanged and reproduced; the third corpus only narrows where it applies.
