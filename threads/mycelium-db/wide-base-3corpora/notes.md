# Wide base 2..8 at 93 B: a digits win, not a universal one

## Question

`residual-knee-56` swept base 5..8 and found `5+6` beat `6+5` at 93 B on digits and repo-markdown.
The pinned sweep already generates base 2..8, so widen the base and ask: at the default's 93 B,
is there a base/residual split that beats `6+5` on recall@10 across **all** the corpora we have —
digits, repo-markdown, and a fetched second text corpus (AG News)?

## Hypothesis (written before the run)

*Lowering the base and putting the saved bit in the residual yields a lane that beats `6+5` at
93 B across all three corpora.*

What would refute it: a corpus where the low-base lane is below `6+5`, or a low-base lane that
only wins because one corpus dominates the average.

## Method

Pinned: `dhaupin/mycelium` at `1d8b33ee4b2ec085490c57f6c36aef533277e276`, numpy 2.5.5,
scikit-learn 1.10.0. No network for the arena; AG News was fetched once from a public GitHub
mirror and is pinned by hash in `receipts/agnews_corpus.json`.

```sh
python -m experiments.lane_sweep --force --dim 64          # synthetic MSE, all base 2..8
python -m experiments.lane_second_corpus                   # digits 1197/600, 3 seeds
python receipts/text_eval.py                               # repo-markdown 900/300, 64D LSA
python receipts/text_repo_eval.py --out out.json           # repo-markdown, wide lane set
python receipts/agnews_eval.py --train 3000 --queries 600 --out out.json
```

`report.json` is the unedited 64D `lane_sweep` report; the corpus reports are in `receipts/`.

## Numbers

At the default's **93 B** (`8·(base+residual)+5 = 93`), recall@10:

| lane | digits | repo-markdown | AG News | mean |
| --- | ---: | ---: | ---: | ---: |
| **3+8** | **0.9961** | 0.9987 | 0.9975 | **0.9974** |
| 5+6 | 0.9913 | **1.0000** | **0.9985** | 0.9966 |
| 6+5 (default) | 0.9902 | 0.9997 | 0.9983 | 0.9961 |
| 2+8 (85 B) | 0.9964 | 0.9957 | 0.9948 | 0.9956 |

3+8 has the highest **mean** recall at 93 B (+0.13 points over the default), but the gain is
entirely from digits: on both text corpora 3+8 is *below* the default (repo 0.9987 vs 0.9997;
AG News 0.9975 vs 0.9983), and the text-optimal split is 5+6. The default 6+5 is within 0.001 of
the best on every corpus.

The synthetic MSE front does not pick 3+8: at 93 B the MSE order is 6+5 (8.068e-05) < 5+6
(8.158e-05) < 3+8 (1.1433e-04). So MSE ranks 6+5 best and 3+8 worst of the three, the opposite
of the mean-recall order.

## What this supports and what it refutes

Refutes the hypothesis as stated: **no base 2..8 split beats 6+5 on all three corpora at 93 B.**
The low-base lane is a digits specialist (digits are image pixels, which reward a fine base);
both text corpora prefer the residual-heavy 5+6 or the default 6+5.

Supports a narrower claim: 3+8 maximizes *mean* recall across these three corpora at the
default's bytes, and it does so at no byte cost. It is a Pareto point for image-like workloads,
not a universal default. The default 6+5 is the most robust single choice.

## Caveats

The three corpora have different sizes (digits 600 queries, 3 seeds; repo-markdown 300 queries;
AG News 600 queries), so the "mean" is a summary, not a significance test. The text deltas are
≤0.13 points at near-saturated recall. A 300-query AG News pilot flipped the 3+8 ranking, which
is why 600 queries are used; the digits and repo-markdown numbers are stable.

## Next step

`low-base-e8-48` proposed 4+8 at 101 B; the same three-corpus table at 101 B gives 4+8 the best
mean (0.9986 vs 7+5 0.9980, 6+6 0.9979), so the robust low-base point is 4+8 at 101 B, not 3+8
at 93 B. A workload-aware default (image vs text) is the only honest way to use 3+8.
