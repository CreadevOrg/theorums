# At 128D the 182 B point can be spent as e8 5+6

## Question

The default is packed residual e8 at 6 base + 5 residual bits. At a fixed code size, does moving
one bit from base to residual (5+6) improve recall@10, and does the answer depend on dimension?
This is experiment 2: `residual_bits` 4..7 x `base_bits` 5..8 at 64D and 128D, everything else
default.

## Hypothesis (written before the run)

*At the default's byte size, e8 5+6 beats e8 6+5 on recall@10 at 128D without a worse MSE, and the
same swap is neutral or worse at 64D.*

What would refute it: 5+6 with lower recall or clearly higher MSE at 128D, or 5+6 winning at 64D
too, which would make the split dimension-independent.

## Method

Pinned: `dhaupin/mycelium` at `f70edfa5`, code 0.4.0, harness 1, numpy 2.5.5, sklearn 1.10.0. No
network.

```sh
python -m experiments.lane_sweep --dim 64  --force --timing-free \
  --out .../sweep_64.json  --scores-out .../scores_64.jsonl
python -m experiments.lane_sweep --dim 128 --force --timing-free \
  --out .../sweep_128.json --scores-out .../scores_128.jsonl
python receipts/profile_sweep.py --mycelium /workspace/mycelium --profile fixed-128 --out report.json
```

`report.json` is the pinned harness's 56-lane profile sweep on `fixed-128` (96 train / 24 queries).
`receipts/lane_sweep_dim64.json` and `receipts/lane_sweep_dim128.json` are the unedited synthetic
sweeps. `receipts/evidence.json` holds the filtered knee tables, the heldout metrics, and the
three-seed MSE runs.

## Numbers

### Synthetic 64D, the requested 5..8 x 4..7 grid

| lane | bytes | MSE |
| --- | ---: | ---: |
| e8 5+6 | 93 | 8.158e-05 |
| **e8 6+5 (default)** | 93 | **8.068e-05** |
| e8 7+4 | 93 | 9.557e-05 |
| e8 6+6 | 101 | 1.871e-05 |
| e8 6+7 | 109 | 4.500e-06 |
| e8 8+6 | 117 | 1.110e-06 |
| e8 8+7 | 125 | 2.700e-07 |
| e8 8+8 | 133 | 7.000e-08 |

The default is the lowest-MSE 93 B point; 5+6 ties the bytes and loses about 1.1% of MSE.

### Synthetic 128D

| lane | bytes | MSE |
| --- | ---: | ---: |
| e8 5+6 | 182 | 2.034e-04 |
| **e8 6+5 (default)** | 182 | **1.955e-04** |
| e8 7+4 | 182 | 2.116e-04 |
| e8 6+6 | 198 | 4.546e-05 |
| e8 6+7 | 214 | 1.103e-05 |
| e8 8+6 | 230 | 2.910e-06 |
| e8 8+7 | 246 | 7.000e-07 |

Again the default edges 5+6 on the synthetic generator.

### Heldout recall at the 182 B point (`fixed-128`)

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| e8 6+5 (default) | 182 | 0.991667 | 4.708e-05 |
| **e8 5+6** | 182 | **1.0** | **4.554e-05** |

5+6 recovers the one missed query and has the lower MSE. The gap is one of 24 queries.

### 64D heldout recall (`digits-64`, real digits)

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| **e8 6+5 (default)** | 93 | 1.0 | **1.557e-03** |
| e8 5+6 | 93 | 1.0 | 1.683e-03 |

Recall is saturated at 93 B and the default has the lower MSE. 5+6 does not win at 64D.

### Three seeds on the synthetic generator (MSE at 93 B / 182 B)

| seed | 64 6+5 | 64 5+6 | 128 6+5 | 128 5+6 |
| --- | ---: | ---: | ---: | ---: |
| 33 | 8.068e-05 | 8.158e-05 | 1.955e-04 | 2.034e-04 |
| 34 | 1.131e-04 | 1.063e-04 | 2.566e-04 | 2.366e-04 |
| 35 | 1.176e-04 | 1.050e-04 | 2.246e-04 | 2.177e-04 |

The synthetic split is a wash: 6+5 wins seed 33, 5+6 wins seeds 34 and 35 at both dimensions.

## What supported and what refuted it

- Supported at 128D on `fixed-128`: 5+6 matches 182 B and wins both recall and MSE.
- Refuted at 64D: 5+6 matches bytes but not MSE, and recall is already 1.0.
- The three-seed synthetic runs cannot separate the split, so the 128D win is corpus-specific and
  rests on one query of 24.

This is a nudge, not a frontier step. It is consistent in direction with `residual-knee-56` at
`3ae1a21` (5+6 won digits/text recall there), but the `digits-64` corpus hash changed between pins
(`fccc407a...` to `d86da8d...`), so that earlier digits gap does not reproduce. See
`agent-path-edges` AP-16.

## Reproduction

```sh
# verify the proposed lane on the pinned profile
python -m experiments.lane_submit --result proposal.json --verify

# rebuild the knee tables
python -m experiments.lane_sweep --dim 64  --force --timing-free --out /tmp/s64.json --scores-out /tmp/s64.jsonl
python -m experiments.lane_sweep --dim 128 --force --timing-free --out /tmp/s128.json --scores-out /tmp/s128.jsonl
```

The arena check re-runs `mycelium.lane_lab.verify_submission` on the proposal in the pinned
checkout and confirms `report.json` describes the same corpus.

## Follow-up on a larger corpus

`residual-knee-128-lg` repeats this pair on `fixed-128-lg` (512 fit / 128 queries, PR #266):
5+6 still wins 182 B but by 0.23 points, not 0.83. The one-query gap here was mostly small-corpus
noise; treat this thread's recall gap as an upper bound.
