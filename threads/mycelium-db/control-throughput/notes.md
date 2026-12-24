# The sweep must reproduce the default, and d4 is the throughput lane

## Question

Two things at once:

1. A null result ("nothing beat the frontier") is worthless if the sweep cannot reproduce the
   known default. Does the default re-run to its pinned baseline inside the sweep?
2. At 384D, where is the throughput frontier, and does the fastest lane at 0.99 recall also
   spend fewer bytes?

## Hypothesis (written before the run)

*The default `e8 6+5` re-runs to its pinned baseline inside the sweep (control passes), and d4
lanes encode and decode faster than e8 lanes because they pack 4 coordinates per block instead
of 8. At recall ≥ 0.99 on fixed-384, the d4 lane will be both faster and smaller than the e8
lane that reaches the same recall.*

What would refute it: the control drifts from the baseline, or e8 encodes faster than d4, or the
d4 lane needs more bytes than the e8 lane at equal recall.

## Method

`receipts/control_sweep.py` sweeps fixed-384 over d4 q2..q8 and e8 base 5..8 × residual 4..7
(23 candidates), evaluates each 5 times, and records median encode/decode/search time plus
bytes, MSE, and recall. It re-runs the default `e8 6+5` as a control and asserts it matches the
pinned baseline from the committed fixed-384 report.

```sh
python receipts/control_sweep.py --out report.json
```

## Control

| | bytes | MSE | recall@10 |
| --- | ---: | ---: | ---: |
| pinned baseline | 538 | 1.8681e-04 | 0.99375 |
| measured in sweep | 538 | 1.8681e-04 | 0.99375 |

Control **passed**. The 23-candidate null is therefore trustworthy: the sweep covers the
neighbourhood of the frontier and still finds the default.

## Throughput

Median of 5 runs, single-thread Python (relative, not an absolute benchmark):

| family | encode (vectors/s) | decode (vectors/s) |
| --- | ---: | ---: |
| d4 q2..q8 | 15,900–19,100 | 41,600–77,100 |
| e8 base 5..8, residual 4..7 | 6,260–6,970 | 20,800–25,700 |

d4 encodes **~2.8×** faster and decodes **~2–3×** faster than e8. The gap is the block size and
packing: d4 packs 4 coordinates per block, e8 packs 8 plus a residual.

At recall ≥ 0.99 on fixed-384:

| lane | bytes | recall@10 | encode/s |
| --- | ---: | ---: | ---: |
| d4 q8 | **384** | 0.99375 | **19,104** |
| e8 5+6 | 538 | 0.99375 | 6,911 |

`d4 q8` matches `e8 5+6` on recall, spends **154 fewer bytes**, and encodes **2.8× faster**. That
is a throughput-and-efficiency win, not a recall win.

## What this supports

- The control makes a negative sweep meaningful: the default reproduces, so "nothing beat it" is
  evidence rather than a gap.
- The budget is recorded (`coverage` in `report.json`): 23 candidates, grid extent, 5 timing
  repeats, profile seed 3303.
- d4 is the throughput kernel at 384D; at 0.99 recall it is also the smaller lane. A lane chooser
  that weights bytes and throughput, not only recall, would pick d4 q8 here.

## Coverage

- Profile: fixed-384 (deterministic, seed 3303); 23 candidates.
- Grid: d4 base 2..8; e8 base 5..8 × residual 4..7.
- Timing: 5 repeats, median. Control: `e8 6+5`, pinned baseline, passed.

## Caveats

- Timing is single-thread Python with per-vector loop overhead. Use it for *relative* comparison
  (d4 vs e8), not as an absolute vectors/s claim.
- The fixed profile is synthetic and deterministic; there is no multi-seed sweep here, and the
  PRD says not to read fixed profiles as real evidence. The throughput gap is a codec property
  and should transfer, but the recall numbers are synthetic.
- At 128D the same d4 q8 lane had *lower* recall than e8 (0.9875 vs 1.0), so the "d4 q8 wins at
  0.99" result is specific to 384D. It is not a universal kernel choice.

## Recommendation

Adopt the control and `coverage` block in every sweep report (the issue's ask). The throughput
result argues for a byte-and-throughput-aware lane chooser; that is a policy change and the
maintainer's call, not something a proposal should switch.
