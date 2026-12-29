# 1M codes: d4 stays fast, the recall gap grows

## Question

The 100k pilot showed d4 64 B remains the throughput lane but its recall gap
to 93 B widens. Does that hold at 1M codes, and does flat search become
byte-sensitive?

## Hypothesis (written before the run)

*At 1M codes d4 64 B remains the fastest encoder/decoder and smallest index,
its recall gap to 93 B is at least the 100k gap, and flat search time is still
independent of byte width.*

What would refute it: d4 losing its encode/decode advantage, a recall gap
smaller than at 100k, or search time tracking bytes.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1. Corpus `build_corpus(64, 1001000, clusters=256, seed=3301)`: first 1M
fit, last 1k queries. Three lanes, Hadamard seed 123. Truth and recall are
computed in 20-query chunks so the full 1M distance matrix is never resident.

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/scale_1m.py
```

## Numbers

| lane | B | index | fit ms | encode ms | decode ms | search ms | recall@10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| d4 q8 | 64 | **64 MB** | 751.3 | **44,238** | **11,239** | 21,507 | 0.9347 |
| e8 5+5 | 85 | 85 MB | 473.5 | 127,198 | 39,409 | 21,240 | 0.9767 |
| e8 6+5 | 93 | 93 MB | 467.7 | 127,657 | 41,704 | **21,148** | **0.9866** |

At 1M codes:

* d4 encodes **2.87-2.89x** faster and decodes **3.51-3.71x** faster;
* d4's index is 64 MB vs 93 MB (31% smaller);
* d4 recall is **5.19 points** behind 93 B, up from 4.43 at 100k and 1.28 at
  10k on the easier corpora;
* 85 B is within **0.99 points** of 93 B;
* flat search is flat: 21.1-21.5 s, within 2%, despite the byte difference.

The search result is consistent with the stored-scan finding: the scan is
compute-bound on decoded floats, so the smaller code does not make it faster.

## Result

Supported. The throughput/size lane scales; the accuracy cost grows. 85 B is
the better large-index trade if 0.99 points behind 93 B is acceptable, while
64 B is a 5-point accuracy concession for 2.9x encode and 3.5x decode speed.

This is a 1M-code pilot, not a 10M-code or IVF/nprobe result. The arena report
for the 64 B proposal still reproduces at 64 B / MSE `3.217760e-03`.
