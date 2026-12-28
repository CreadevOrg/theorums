# Refuted at 128D: e8 5+6 is not a stable same-byte winner over 6+5

## Question

At 128D the default `e8 6+5` costs 182 B per code (`16 * (6 + 5) + 6`). Does moving one bit
from the base to the residual at the same byte budget improve recall@10, and does it hold on
the fixed 128D profile and on a 128D text holdout?

## Hypothesis

*At 182 B, `e8 5+6` beats `e8 6+5` on recall@10 on the registered `fixed-128-lg` profile and
does not lose MSE; on a 128D repo-markdown text holdout it should be at least neutral and
should lower MSE.*

What would refute it: `5+6` recall below `6+5` on `fixed-128-lg`, or clearly higher MSE on
either corpus. A second text split (seed 13) is the confirmation run; seed 7 and the fixed
profile are the discovery set.

## Method

Pinned checkout: `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, Node 24.22.3. No network.

```sh
python -m experiments.lane_sweep --profile fixed-128-lg --force --timing-free \
  --out report.json --scores-out scores-fixed-128-lg.jsonl
python -m experiments.lane_sweep --profile fixed-128 --force --timing-free \
  --out fixed-128.json --scores-out scores-fixed-128.jsonl
python receipts/text_eval.py --dim 128 --out text-128.json
python receipts/conformance.py --kernel e8 --dim 128 --base 5 --residual 6 \
  --mycelium /workspace/mycelium --out receipts/conformance.json
```

`report.json` is the unedited 56-lane `lane_sweep` output on `fixed-128-lg` (512 fit / 128
queries, corpus `74acfcd3…`, 56 passed, 17 Pareto rows). `proposal.json` is the data-only
submission for `e8.v1.d128.b8.q5.r6`; the recall evidence is in `receipts/`.

## Numbers

### Fixed 128D profiles

| profile | lane | bytes | recall@10 | MSE |
| --- | --- | ---: | ---: | ---: |
| fixed-128-lg (512/128) | e8 6+5 (default) | 182 | 0.995313 | 5.120e-05 |
| fixed-128-lg (512/128) | **e8 5+6** | 182 | **0.997656** | **5.101e-05** |
| fixed-128 (96/24) | e8 6+5 (default) | 182 | 0.991667 | 4.708e-05 |
| fixed-128 (96/24) | **e8 5+6** | 182 | **1.000000** | **4.554e-05** |

The fixed-128-lg gain is **+0.234 recall points** at identical bytes, with a 0.4% lower MSE.
The 24-query `fixed-128` profile recovers its one missed query and has 3.3% lower MSE.

Latency was not used to rank the lanes: both are 182 B with flat search, and the proposal's
timings are single-run advisory on a shared host, not a controlled benchmark.

### 128D repo-markdown text (seed 7, 900/300)

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| e8 6+5 (default) | 182 | 0.998667 | 6.50e-06 |
| **e8 5+6** | 182 | **0.998667** | **6.36e-06** |

Recall is a tie; MSE is 2.2% lower. At 128D text, `7+4` has a slightly higher recall (0.999000)
but a higher MSE (7.11e-06), so `5+6` is the conservative same-byte improvement.

### The same swap at 64D (context)

`5+6` at 93 B is not the strongest 64D candidate (see `residual-4r7-93b`), but it is also not
worse than the default:

| metric | 6+5 | 5+6 |
| --- | ---: | ---: |
| digits recall@10 | 0.990167 | 0.991278 |
| digits MSE | 0.01125298 | 0.00966272 |
| text-64 recall@10 | 0.997333 | 0.998000 |
| text-64 MSE | 3.65e-06 | 3.65e-06 |

## Confirmation

The confirmation is a 128D text split with seed 13, not used in the discovery table.
See `receipts/confirmation.json`.

| split | 6+5 recall@10 | 5+6 recall@10 | delta |
| --- | ---: | ---: | ---: |
| text-128 seed 13 (900/300) | 1.000000 | 0.999000 | **-0.100 points** |

MSE on that split is 4.66e-06 for `6+5` and 4.63e-06 for `5+6`; the swap still lowers MSE,
but it loses one query.

## What supports and what refutes

Supports: on two fixed 128D profiles, `5+6` has higher recall than `6+5` at the same 182 B,
and its MSE is lower, not higher. At 64D the same swap also improves digits recall and lowers
digits MSE.

Refutes: the cross-corpus part of the hypothesis. On text seed 7 recall ties; on text seed 13
`5+6` loses one query (1.000000 to 0.999000). The fixed-profile gain is real but scoped to the
synthetic generator: it is 0.23 points with 128 queries, and the 24-query profile result is a
single query. So `5+6` is not a robust same-byte recall winner at 128D.

For the hypothesis to hold as stated, a 128D text split would have to show `5+6` at least
neutral on recall. The seed-13 split does not. Keep `6+5` as the robust default until a native
128D real corpus changes this.

## Status and next step

`abandoned`: the candidate is valid data, reproduces on `fixed-128-lg`, and encodes identical
bytes in Python and Node, but the cross-corpus claim is refuted by the seed-13 text split. The
fixed-profile gain is a useful scoped observation, not a promotion case. This thread changes
no default lane, release constant, or existing collection.

Next: fetch a native 128D real corpus (SIFT or MNIST-PCA) and repeat the 182 B comparison. If
the same-byte gain becomes stable there, reopen the candidate; until then the negative result
stands.
