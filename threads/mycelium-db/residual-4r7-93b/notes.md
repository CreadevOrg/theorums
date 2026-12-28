# At 93 B the recall-optimal split is residual-heavy: e8 4+7 beats the 6+5 default

## Question

The default lane is `packed-residual-e8` with 6 base bits and 5 residual bits. At 64D that is
93 B per code (`8 * (6 + 5) + 5`). Hold the byte budget fixed and ask which base/residual split
maximises recall@10 on the held-out corpora. This is experiment 2: `residual_bits` 4..7 against
`base_bits` 5..8, everything else at the default (identity transform, per-block-center-scale
fit, little-endian-contiguous packing, flat search).

## Hypothesis

*At the default's 93 B, moving bits from the base to the residual improves recall@10 on the
held-out corpora. The within-grid candidate is `e8 5+6`; widening the base to 4 gives the
stronger `e8 4+7`, which should beat `6+5` on both digits and repo-markdown text at the same
bytes.*

What would refute it: `4+7` recall at or below `6+5` on either held-out corpus, or a per-seed
digits result with the wrong sign. A second, independent split (digits seed 31 and text seed
13) is the confirmation run; the seed 7/11/23 digits split and text seed 7 are the discovery
set, and the confirmation is reported separately.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, Node 24.22.3. No network.

```sh
python -m experiments.lane_sweep --force \
  --out baseline-64.json --scores-out scores-64.jsonl
python -m experiments.lane_second_corpus                 # digits 1197/600, seeds 7/11/23
python receipts/text_eval.py --dim 64 --out text-64.json # repo-markdown 900/300, seed 7
python receipts/conformance.py --kernel e8 --dim 64 --base 4 --residual 7 \
  --mycelium /workspace/mycelium --out receipts/conformance.json
```

`report.json` is the unedited 64D `lane_sweep` output (56 candidates, 56 passed, 0 failed,
15 Pareto rows, corpus `e2c290ba…`). `proposal.json` is the data-only submission for
`e8.v1.d64.b8.q4.r7`; `receipts/` holds the unedited digits summary, the text report, the
compact evidence tables, and the Python/Node byte-identity receipt.

## Numbers

### Requested grid at 93 B (64D)

| lane | bytes | synthetic MSE | digits recall@10 | text recall@10 |
| --- | ---: | ---: | ---: | ---: |
| e8 5+6 | 93 | 8.158e-05 | 0.991278 | 0.998000 |
| **e8 6+5 (default)** | 93 | **8.068e-05** | 0.990167 | 0.997333 |
| e8 7+4 | 93 | 9.557e-05 | 0.989167 | 0.998333 |
| **e8 4+7 (candidate)** | 93 | 8.901e-05 | **0.994389** | **0.998333** |

The synthetic MSE front keeps 6+5 at 93 B. Recall does not: `4+7` is the best 93 B lane on
digits and ties `7+4` for the best on repo-markdown. `5+6` is the best member of the requested
base 5..8 grid; `4+7` is the same hypothesis one base bit lower and is the candidate here.

### Candidate versus default

| metric | 6+5 | 4+7 | delta |
| --- | ---: | ---: | ---: |
| bytes | 93 | 93 | 0 |
| digits recall@10 (3 seeds) | 0.990167 | 0.994389 | **+0.422 points** |
| digits MSE | 0.01125298 | 0.00577505 | -48.7% |
| text recall@10 (seed 7) | 0.997333 | 0.998333 | +0.100 points |
| text MSE | 3.65e-06 | 4.03e-06 | +10.4% |
| synthetic MSE | 8.068e-05 | 8.901e-05 | +10.3% |

Digits per seed (candidate minus default): seed 7 **+0.367**, seed 11 **+0.417**, seed 23
**+0.483** points. The sign is positive on all three seeds. Digits MSE is lower on every seed;
text and synthetic MSE are slightly higher.

A dedicated pinned latency run (`taskset -c 0`, one BLAS/OpenMP thread, 10,000 vectors, 200
queries, 9 repetitions, both lane orders; `receipts/latency_93b*.json`) finds no penalty:
encode and search are within 1%, and 4+7 decode is about 11% faster (321 ms versus 364 ms).
Latency therefore does not break the tie either way.

### Follow-up: it does not generalize to real 64D corpora

A separate thread (`real-4r7-64`) runs SIFT-PCA64 and MNIST-PCA64, seeds 7/11/23. The 93 B
4+7 win disappears: SIFT is **-0.010 points** and MNIST is **0.000 points** versus 6+5, with
higher MSE on both and negative signs on two of three seeds. This thread's claim is scoped to
digits and LSA text; it is not evidence for a general default change.

### Confirmation on independent splits

The confirmation run used digits seed 31 and repo-markdown text seed 13, neither used in the
discovery table. Results are in `receipts/confirmation.json`.

| split | 6+5 recall@10 | 4+7 recall@10 | delta |
| --- | ---: | ---: | ---: |
| digits seed 31 (1197/600) | 0.987333 | 0.993333 | **+0.600 points** |
| text seed 13 (900/300) | 0.998667 | 0.999000 | +0.033 points |

## What supports and what refutes

Supports: at an identical 93 B, a residual-heavy split beats the default on recall@10 on both
held-out corpora, on every discovery seed, and on the independent confirmation splits. It also
lowers digits MSE by about half.

Refutes: the claim that `4+7` is a free win. The synthetic MSE harness ranks 6+5 above 4+7
(8.068e-05 vs 8.901e-05) and text MSE is 10% higher, so this is a recall-first candidate at
fixed bytes, not an MSE or rate-floor win. The digits gain is much larger than the text gain;
the text delta is within about one query at 300 queries. `4+7` is not on the pinned MSE Pareto
front.

## Status and next step

`verified`: the data-only proposal reproduces on the pinned corpus, Python and Node encode the
same 93 B codes, and the recall evidence is consistent across discovery and confirmation
splits. Promotion is the maintainer's call through the ladder; this thread changes no default
lane, release constant, or existing collection.

Next: a neural text embedding and an image corpus other than digits would separate a modality
effect from an LSA effect. If the recall gain does not survive those, the default should stay
6+5.
