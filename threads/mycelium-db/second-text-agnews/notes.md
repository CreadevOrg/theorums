# A fetched second text corpus (AG News): what generalizes and what does not

## Question

`residual-knee-56` found `5+6` beat `6+5` at 93 B on digits and repo-markdown; `low-base-e8-48`
found `4+8` beat `7+5` at 101 B on both. Those were two corpora. Do the wins hold on a **third,
independent** text corpus, fetched rather than local?

## Hypothesis (written before the run)

*Both the residual-knee result (5+6 ≥ 6+5 at 93 B) and the low-base result (4+8 > 7+5 at 101 B)
generalize to an independent text corpus.*

What would refute it: an independent text corpus where 6+5 ≥ 5+6 at 93 B, or 7+5 ≥ 4+8 at 101 B.

## Method

Pinned: `dhaupin/mycelium` at `1d8b33ee4b2ec085490c57f6c36aef533277e276`, numpy 2.5.5,
scikit-learn 1.10.0. The corpus is AG News (120k news snippets) fetched from
`raw.githubusercontent.com/mhjabreel/CharCnn_Keras/master/data/ag_news_csv/train.csv`; text is
title + description, embedded with the repo's LSA pipeline (TF-IDF 1-2 grams, 64D SVD,
L2-normalised). 20 Newsgroups, the repo's own default fetch, returns HTTP 403 here, so AG News
is the fetched substitute.

```sh
python receipts/agnews_eval.py --train 3000 --queries 600 --out out.json
```

A 300-query pilot was too noisy (it ranked 3+8 best at 93 B and 4+8 behind 7+5); the numbers
here use 600 queries. The corpus hash is pinned in `receipts/agnews_corpus.json`.

## Numbers

Recall@10, three corpora (AG News is the new one):

| lane | bytes | digits | repo-markdown | AG News |
| --- | ---: | ---: | ---: | ---: |
| 6+5 (default) | 93 | 0.9902 | 0.9997 | 0.9983 |
| **5+6** | 93 | 0.9913 | **1.0000** | **0.9985** |
| 3+8 | 93 | 0.9961 | 0.9987 | 0.9975 |
| 7+5 | 101 | 0.9956 | 0.9990 | **0.9995** |
| **4+8** | 101 | **0.9973** | **0.9993** | 0.9992 |
| 6+6 | 101 | 0.9953 | 0.9990 | 0.9993 |

At 93 B, **5+6 ≥ 6+5 on AG News (0.9985 vs 0.9983)**, as on repo-markdown (1.0000 vs 0.9997).
The residual-knee result generalizes to text.

At 101 B, **7+5 (0.9995) edges 4+8 (0.9992) on AG News**, while 4+8 wins on digits and
repo-markdown. The low-base result does **not** generalize to this corpus. The gaps are ≤0.03
points at near-saturated recall.

## What this supports and what it refutes

Supports: 5+6 ≥ 6+5 at 93 B on both text corpora. Text prefers the residual bit at 93 B.
Refutes: that 4+8 is a universal 101 B winner; on AG News the base-heavy 7+5 is (barely) best,
and 6+6 is between them. So the 101 B base/residual ordering is corpus-dependent too.

The broader reading: at 93–101 B recall is near saturation and the splits are within ~0.2 points
of each other; only a *mean* across corpora (see `wide-base-3corpora`) separates them, and that
mean is dominated by digits. The default 6+5 is a defensible robust choice.

## Caveats

AG News is a single deterministic split (3000 fit / 600 queries, one seed); repo-markdown is
900/300; digits is 3 seeds. LSA is not a neural embedding. A 300-query pilot was noisy, so the
600-query result is the one reported, but the 5+6 vs 6+5 gap (0.0002) is still within noise —
the claim is "no disadvantage", not "a significant gain".

## Next step

A neural text embedding (e.g. a small sentence encoder) and a second real image corpus would
test whether the digits/text split is about modality or about the LSA transform. Until then,
treat all 93–101 B split differences as noise-level and keep the default.
