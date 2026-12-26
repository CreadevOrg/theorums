# On 128 queries the 5+6 gain at 182 B is 0.23 points

## Question

`residual-knee-128` compared `e8 5+6` with the default `e8 6+5` on `fixed-128`, which has 96 fit
vectors and only 24 queries. The 5+6 point won both recall and MSE there, but the recall gap was
exactly one query. This thread repeats the comparison on `fixed-128-lg` (512 fit vectors, 128
queries), added in mycelium PR #266 for this purpose.

## Hypothesis (written before the run)

*At 182 B, e8 5+6 beats e8 6+5 on recall@10 and MSE on `fixed-128-lg`, and the 24-query gap
shrinks toward the true effect rather than disappearing.*

Refuted by: 6+5 equal or better on either metric, or the 5+6 gain vanishing.

## Method

Pinned: `dhaupin/mycelium` at `513e77ae` (the PR #266 squash), code 0.4.0, harness 1, numpy
2.5.5, sklearn 1.10.0. No network.

`report.json` is the pinned harness's 56-lane profile sweep on `fixed-128-lg`; `proposal.json` is
`e8.v1.d128.b8.q5.r6` on that profile. `receipts/evidence.json` holds the candidate rows, the
24-query comparison, and the `check_profiles` audit. A fixed profile has no seeds to vary;
`receipts/conformance.txt` is the 224-lane Python/Node grid at this pin.

## Numbers

### `fixed-128-lg` (512 fit / 128 queries)

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| e8 7+4 | 182 | 0.994531 | 5.628e-05 |
| e8 6+5 (default) | 182 | 0.995313 | 5.120e-05 |
| **e8 5+6** | 182 | **0.997656** | **5.101e-05** |
| e8 6+6 | 198 | 0.999219 | 1.205e-05 |
| e8 4+4 | 134 | 0.974219 | 4.644e-03 |
| d4 q8 | 128 | 0.979688 | 1.624e-03 |

### The same pair on 24 and 128 queries

| profile | queries | 6+5 recall | 5+6 recall | gap |
| --- | ---: | ---: | ---: | ---: |
| fixed-128 | 24 | 0.991667 | 1.0 | 0.83 points (one query) |
| fixed-128-lg | 128 | 0.995313 | 0.997656 | 0.23 points |

## What supported and what refuted it

- Supported: 5+6 is still the better 182 B split on both recall and MSE with 128 queries.
- Refuted: the size of the effect. On 24 queries it looked like 0.83 points; with 128 it is 0.23
  points and a 0.4% MSE edge. That is a nudge, not a frontier step.
- The better knee is 6+6 at 198 B: +0.16 recall points and 4.2x lower MSE for +16 B.

The 24-query profile overstated the effect, which is exactly why the larger corpus exists. The
default stays; a maintainer who wants the 0.23 points at the same bytes now has a number with
enough queries behind it to judge.

## Guard

At this pin `check_profiles(("fixed-128-lg", "fixed-128", "synthetic-64"))` returns `ok` for all
three. `build_profile` asserts every named digest and raises `ProfileHashMismatch` on drift (PR
#266), so this thread's `74acfcd3...` cannot silently become a different corpus.

## Reproduction

```sh
python -m experiments.lane_submit --result proposal.json --verify
python receipts/profile_sweep.py --mycelium /workspace/mycelium --profile fixed-128-lg --out report.json
python -c "from mycelium.lane_lab import check_profiles; print(check_profiles())"
```

The arena check re-runs `verify_submission` on the proposal in the pinned checkout and confirms
`report.json` describes the same corpus.

The 198 B point is its own thread: `residual-knee-128-lg-6r6`.
