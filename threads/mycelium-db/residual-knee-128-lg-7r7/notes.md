# At 230 B, e8 7+7 reaches recall 1.0 and dominates 8+6

## Question

The 198 B point on `fixed-128-lg` is `e8 6+6` (recall@10 0.999219, MSE 1.205e-05).
The sweep also has a 230 B pair: `e8 7+7` and `e8 8+6` are the same number of bytes
and, in the report, the same MSE. Is the larger base or the larger residual the
better split at that byte cost, and is either one a real high-precision point?

## Hypothesis (written before the confirmation run)

*At 230 B on `fixed-128-lg`, `e8 7+7` reaches recall@10 1.0 and dominates `e8 8+6`
at the same bytes; the 230 B point is therefore a high-precision step above the
198 B `6+6` knee, bought with 32 more bytes, not just a lower-MSE artifact.*

What would refute it: `7+7` recall below 1.0, `8+6` recall at least as high at
230 B, or no recall/MSE gain over `6+6` for the extra 32 B.

The 56-lane sweep surfaced the row. This thread's confirmation run re-ran the
candidate after the hypothesis above was written; the sweep report is the
unedited harness output, not a hand-built table.

## Method

Pinned: `dhaupin/mycelium` at `61384e4c`, code 0.5.0, harness 1, numpy 2.5.5,
scikit-learn 1.10.0. Corpus: registered `fixed-128-lg` (512 fit vectors, 128
queries, hash `74acfcd3…`), deterministic generator, so there are no seeds to
vary.

```sh
python -m mycelium lane profiles --check --json          # 10/10 hashes ok
python -m experiments.lane_sweep --profile fixed-128-lg --force --timing-free \
  --out report.json --scores-out /tmp/lane_scores.jsonl
python -m experiments.lane_worker --lane e8.v1.d128.b8.q7.r7 \
  --profile fixed-128-lg --output proposal.json
python -m experiments.lane_submit --result proposal.json --verify
```

`report.json` is the timing-free 56-lane sweep (56/56 passed, 17 Pareto rows).
`proposal.json` is the data-only submission; its timing fields are advisory and
the verifier compared bytes, MSE, self-hit, recall, and query count.
`receipts/profiles.json` is the full pinned-profile guard output.
`receipts/conformance.json` is 256 deterministic vectors encoded and decoded by
Python and Node; `code_nbytes` is 230 in both, encode bytes are identical, and
decode is exact (max absolute difference 0.0).

## Numbers on fixed-128-lg (512 fit / 128 queries)

| lane | bytes | recall@10 | MSE |
| --- | ---: | ---: | ---: |
| e8 6+5 (default) | 182 | 0.995313 | 5.120e-05 |
| e8 6+6 (198 B knee) | 198 | 0.999219 | 1.205e-05 |
| e8 7+6 | 214 | 0.997656 | 2.850e-06 |
| e8 8+6 | 230 | 0.999219 | 6.900e-07 |
| **e8 7+7** | **230** | **1.000000** | **6.900e-07** |
| e8 8+7 | 246 | 1.000000 | 1.700e-07 |
| e8 8+8 | 262 | 1.000000 | 4.000e-08 |

Relative to the 182 B default, `7+7` is +48 B, +0.46875 recall points, and
74.2x lower MSE. Relative to the 198 B `6+6`, it is +32 B, +0.078125 recall
points, and 17.5x lower MSE. The exact comparison at 230 B is the useful one:
`7+7` and `8+6` have the same bytes and MSE, but `8+6` misses one top-10
neighbour (recall 0.999219) while `7+7` misses none (1.0). The extra residual
bit is the one that removes the miss.

## What supported and what refuted it

- Supported: `7+7` reaches 1.0 on the 128-query profile, and `8+6` does not at
  the same bytes. The candidate is a Pareto row and the smallest 230 B row with
  perfect recall.
- Refuted: any claim that the 230 B row is a free or universal win. It costs 48
  B (26%) over the default for less than half a recall point; at 128 queries the
  ceiling is 1.0, so this corpus cannot show an improvement above that. `6+6`
  remains the better knee when bytes matter.
- `7+6` is not a useful waypoint: it has lower recall than `6+6` while costing
  16 B more. The base bit only pays when the residual keeps pace.

The earlier real SIFT work found the high-byte split ordering to be noisy
(`kernel-128-sift`, `kernel-crossover-robust`), so this is a synthetic-corpus
high-precision candidate, not evidence for a default or a universal split.
A real-128D repeat at 230 B is the next refutation attempt.

## Guard

`lane profiles --check` returned `ok: true` for all ten registered profiles;
`fixed-128-lg` rebuilt to the pinned `74acfcd3…` hash. `build_profile` raises
`ProfileHashMismatch` on drift, and `proposal.json` carries the same corpus hash
as `report.json`. A number without this pin would be an anecdote.

## Reproduction

```sh
python -m mycelium lane profiles --check --json
python -m experiments.lane_sweep --profile fixed-128-lg --force --timing-free \
  --out /tmp/lane_sweep.json
python -m experiments.lane_worker --lane e8.v1.d128.b8.q7.r7 \
  --profile fixed-128-lg --output /tmp/proposal.json
python -m experiments.lane_submit --result /tmp/proposal.json --verify
python receipts/conformance.py --kernel e8 --dim 128 --base 7 --residual 7 \
  --mycelium /workspace/mycelium --out /tmp/conformance.json
```

Promotion stays the maintainer's call through the ladder; this thread does not
change a default lane, release constant, or existing collection.
