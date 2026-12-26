# e8 6+6 at 198 B is the 128D knee

## Hypothesis (written before the run)

*On `fixed-128-lg`, e8 6+6 at 198 B beats the 182 B default e8 6+5 on recall@10 and cuts MSE by
more than 3x for +16 bytes per code.*

Refuted by: 6+6 failing to cut MSE by 3x, or recall not improving.

## Method

Pinned `dhaupin/mycelium` `03545ba6`, `fixed-128-lg` (512 fit / 128 queries, hash
`74acfcd3...`), code 0.4.0, harness 1. `report.json` is the 56-lane sweep on this corpus;
`proposal.json` is `e8.v1.d128.b8.q6.r6`. No seeds: the profile is deterministic.

## Numbers

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| e8 6+5 (default) | 182 | 0.995313 | 5.120e-05 |
| e8 5+6 | 182 | 0.997656 | 5.101e-05 |
| **e8 6+6** | **198** | **0.999219** | **1.205e-05** |
| d4 q8 | 128 | 0.979688 | 1.624e-03 |

## What supported it

- MSE falls 4.25x, from 5.120e-05 to 1.205e-05, for +16 B.
- Recall rises 0.39 points, from 0.995313 to 0.999219, with 128 queries behind it.
- At 128 B d4 q8 is far behind on both metrics (0.9797, 1.624e-03), so 6+6 is the knee when
  bytes can move rather than the cheapest point.

This is a candidate, not a default: the ladder is proposed -> measured -> reproduced -> vetted ->
accepted -> default, and promotion is the maintainer's call. The fixed 182 B tradeoff is
`residual-knee-128-lg`; this thread is the 198 B point beside it.

## Reproduction

```sh
python -m experiments.lane_submit --result proposal.json --verify
```

The arena check re-runs `verify_submission` at the pin and compares `report.json`'s corpus hash.
