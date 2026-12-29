# 1M codes: IVF nprobe=4 is the knee

## Question

Flat 1M search is 21.1-21.5 ms/query and d4 64 B is 5.19 points behind 93 B.
Does an IVF coarse quantizer move the recall/latency frontier at 1M, and at
what memory cost?

## Hypothesis (written before the run)

*An IVF index over d4 64 B codes can reach at least 0.99 recall@10 at 1M codes
with an order-of-magnitude lower per-query latency than flat search, but only
by keeping enough rerank state that the total index is larger than the code
bytes.*

What would refute it: no nprobe point reaching 0.99, no latency win, or a
memory cost that makes the comparison meaningless.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1. Corpus `build_corpus(64, 1000500, clusters=256, seed=3301)`: 1M fit,
500 queries. D4 lane `d4.v1.d64.b4.q8.t1-hadamard-s123` (64 B). Index is the
real `D4IVFPQIndex`: nlist=1024, candidates=300, train_sample=10000, exact
rerank over the original vectors, added in 50k chunks to keep the coarse
assignment matrix bounded.

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/ivf_1m.py \
  --train 1000000 --queries 500 --nlist 1024 --add-chunk 50000 \
  --out receipts/ivf_1m.json
```

Seeds 1 and 2 repeat the 2/4/8 probes (`receipts/ivf_1m_seed*.json`).

## Numbers

Seed 0:

| nprobe | recall@10 | mean scanned | ms/query |
|---:|---:|---:|---:|
| 1 | 0.6384 | 2,124 | 1.077 |
| 2 | 0.8846 | 3,240 | **0.808** |
| 4 | **0.9902** | 4,809 | 1.18 |
| 8 | 1.0000 | 8,858 | 1.329 |
| 16 | 1.0000 | 17,642 | 1.060 |
| 32 | 1.0000 | 35,399 | 1.282 |
| 64 | 1.0000 | 70,681 | 2.132 |

Seed stability at nprobe=4: **0.9902, 0.9948, 0.9926** (seeds 0, 1, 2). At
nprobe=2: 0.8846, 0.8874, 0.8956. At nprobe=8: 1.0 on all three seeds.

Flat 1M baselines from `scale-1m-64`:

| lane | recall@10 | ms/query |
|---|---:|---:|
| d4 64 B flat | 0.9347 | 21.507 |
| e8 93 B flat | 0.9866 | 21.148 |

## Result

Supported. The knee is nprobe=4: **0.990-0.995 recall@10 at about 1.1-1.2 ms/query**,
about **19x** faster than flat search and slightly more accurate than flat
93 B. nprobe=2 is the cheaper point (0.885-0.896 at 0.8 ms); nprobe=8 buys 1.0
for 1.3 ms.

The memory caveat is not small. Measured resident arrays after the build:

| array | bytes |
|---|---:|
| codes | 128,000,000 |
| rerank vectors | 512,000,000 |
| decoded scan chunks | 256,000,000 |
| **total** | **896,000,000** |

Flat 64 B keeps 64 MB of codes (plus transient decoded buffers). So the IVF
index is **14x** the flat code size at 1M, not a 64 MB index. Exact rerank
needs the original vectors, and the current scan path keeps decoded chunks;
a code-domain scan is still the way to remove the decoded 256 MB if it can be
made fast.

The arena report for the 64 B proposal still reproduces at 64 B / MSE
`3.217760e-03`.
