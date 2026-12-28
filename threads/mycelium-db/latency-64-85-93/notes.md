# At 64D, d4 q8 is the throughput lane; 85 B and 93 B are tied

## Question

The frontier so far is ranked on bytes per code and recall@10. Does the smaller
lane also encode, decode and search faster? Which harness can actually answer
that, and at 64D rather than 384D?

## Hypothesis (written before the run)

*At 64D, `d4 q8` at 64 B encodes and decodes faster than `e8 5+5` at 85 B and
`e8 6+5` at 93 B because d4 packs four coordinates per block instead of eight.
The two e8 lanes are tied with each other on encode; flat search is bytes-blind
and therefore identical across all three.*

What would refute it: either e8 lane encodes or decodes faster than d4, or the
85 B and 93 B lanes differ by more than 10% on encode/decode.

## Which harness supports "faster"

* `python -m experiments.lane_sweep` reports `fit_ms`, `encode_ms`, `decode_ms`
  and `search_ms` from one pass over a 128-vector synthetic corpus. Those numbers
  are useful as a smoke test but are not a latency benchmark: one run, no
  warmup, no repetitions, no percentile, and the corpus is tiny.
* `experiments/lane_real.py` / `lane-runs/real_eval.py` also time one encode and
  one decode pass, once. Same limitation.
* `threads/mycelium-db/control-throughput/` is the controlled harness, but it
  measures 384D only (5 repeats, median). It showed d4 is the throughput kernel
  at 384D; it does not answer the 64D question.

This thread adds a controlled 64D benchmark: 3 warmup passes, 9 measured
repetitions, p50 and p95, two real corpora, fixed seeds.

## Method and pins

* Codec repository `dhaupin/mycelium` at
  `02fe1fe97a5ca4a66db5c35f3c77fb668121355b` (code 0.5.1, harness 1), Python
  3.13.15, numpy 2.5.5, scikit-learn 1.10.0, h5py 3.16.0.
* SIFT-128 reduced to 64D by PCA, 10,000 fit / 1,000 queries, seed 7.
* MNIST-784 reduced to 64D by PCA, 5,000 fit / 500 queries, seed 7.
* Hadamard transform seed 123 for all lanes.
* Lanes: `d4.v1.d64.b4.q8`, `e8.v1.d64.b8.q5.r5`, `e8.v1.d64.b8.q6.r5`.
* Encode times all fit vectors, decode times all resulting codes, search times
  the exact flat scan of decoded vectors against the transformed queries and
  top-10 selection. Fit is outside the timed loop.
* Reproducer: `receipts/latency_64.py`; unedited output is
  `receipts/latency.json`. No network.

```sh
PYTHONPATH=/workspace/mycelium python receipts/latency_64.py \
  --sift /workspace/data/sift-128.hdf5 \
  --mnist /workspace/data/mnist-784.hdf5 --out receipts/latency.json
```

## Numbers

SIFT-PCA64, 10,000 vectors, 1,000 queries, 9 reps, p50 / p95 in ms:

| lane | B | encode p50/p95 | decode p50/p95 | search p50/p95 | recall@10 |
|---|---:|---:|---:|---:|---:|
| **d4 q8** | **64** | **464.38 / 481.13** | **105.96 / 109.09** | 175.70 / 186.62 | 0.985100 |
| e8 5+5 | 85 | 1281.31 / 1325.53 | 337.14 / 356.66 | 172.07 / 188.97 | 0.995900 |
| e8 6+5 | 93 | 1275.39 / 1360.34 | 360.63 / 373.91 | 171.52 / 175.61 | 0.997900 |

MNIST-PCA64, 5,000 vectors, 500 queries, 9 reps, p50 / p95 in ms:

| lane | B | encode p50/p95 | decode p50/p95 | search p50/p95 | recall@10 |
|---|---:|---:|---:|---:|---:|
| **d4 q8** | **64** | **247.50 / 259.29** | **53.05 / 60.23** | 43.15 / 50.97 | 0.992200 |
| e8 5+5 | 85 | 644.90 / 675.06 | 171.00 / 177.06 | 43.33 / 68.12 | 0.996800 |
| e8 6+5 | 93 | 645.61 / 667.33 | 181.31 / 191.59 | 43.37 / 64.47 | 0.999400 |

Ratios:

| comparison | encode | decode | search |
|---|---:|---:|---:|
| d4 64 B vs e8 85 B, SIFT | **2.76x faster** | **3.18x faster** | 0.98x |
| d4 64 B vs e8 93 B, SIFT | **2.75x faster** | **3.40x faster** | 0.98x |
| d4 64 B vs e8 85 B, MNIST | **2.61x faster** | **3.22x faster** | 1.00x |
| d4 64 B vs e8 93 B, MNIST | **2.61x faster** | **3.42x faster** | 1.00x |
| e8 85 B vs e8 93 B, encode | 1.00x | 1.07x | 1.00x |

## Result

Supported for encode and decode. The d4 q8 lane at 64 B is **2.6-2.8x faster
to encode** and **3.2-3.4x faster to decode** than either e8 lane on both
corpora. The e8 lanes are tied on encode; the 85 B lane decodes about 6-7%
faster than 93 B, which is consistent with one fewer residual bit but is a small
effect.

The price is recall: 64 B gives up 0.8 points on SIFT (0.9851 vs 0.9979) and 0.7
points on MNIST (0.9922 vs 0.9994) against the 93 B lane. This is the expected
throughput/accuracy trade, not a free speedup.

Search is **not** a bytes win in the in-process harness. Flat search scans
decoded float vectors, so the encoded byte width never enters the distance
computation; all three lanes land within 2% and the differences are noise. The
compact store path is measured separately below.

## Stored-code scan

The compact store path (`mycelium.lane_store`, `flat` / `source="codes"`) is the
place where byte width could enter search. It writes the transformed fit split
into a temporary compact store, then runs the real reader scan over the same
10M (SIFT) / 2.5M (MNIST) candidate pairs, 5 passes. `bytes_read` is the
deterministic counter `candidates * bytes_per_code`.

| corpus | lane | B | candidates | bytes read | search p50 | recall@10 |
|---|---|---:|---:|---:|---:|---:|
| SIFT | d4 q8 | 64 | 10,000,000 | **640.0 MB** | 2223.6 ms | 0.9851 |
| SIFT | e8 5+5 | 85 | 10,000,000 | 850.0 MB | 2259.3 ms | 0.9959 |
| SIFT | e8 6+5 | 93 | 10,000,000 | 930.0 MB | 2219.7 ms | 0.9979 |
| MNIST | d4 q8 | 64 | 2,500,000 | **160.0 MB** | 558.3 ms | 0.9922 |
| MNIST | e8 5+5 | 85 | 2,500,000 | 212.5 MB | 561.3 ms | 0.9968 |
| MNIST | e8 6+5 | 93 | 2,500,000 | 232.5 MB | 561.3 ms | 0.9994 |

The 64 B lane reads **31.2% fewer bytes** than 93 B for the same candidates.
Wall search time does **not** follow: 64 B/93 B is `1.002x` on SIFT and `0.995x`
on MNIST, and all lanes are within 2%. The store reader decodes each code to
float64 before computing distances, so the scan is decode-bound and byte width
never reaches the distance kernel. The byte saving is real in storage and in
the deterministic work counter, but it is not yet a latency saving.

This is the honest limit of "efficient": 64 B is 4x smaller than raw float64 and
31% smaller than 93 B, and it is the throughput lane for encode/decode, but the
current flat reader does not convert the smaller code into a faster scan. A
code-domain distance (ADC over packed codes) would be the next implementation
step; this thread does not claim it.

`receipts/store_scan.json` is the unedited output;
`receipts/store_scan.py` is the reproducer.

## 128D follow-up

The same controlled run at 128D uses d4 q8 (128 B), e8 4+4 (134 B) and e8 6+5
(182 B), on SIFT-PCA128 and MNIST-PCA128, same reps and warmups.

SIFT-PCA128, 10,000 vectors, 1,000 queries:

| lane | B | encode p50 | decode p50 | search p50 | recall@10 |
|---|---:|---:|---:|---:|---:|
| **d4 q8** | **128** | **475.55 ms** | **111.10 ms** | 191.60 ms | 0.987700 |
| e8 4+4 | 134 | 1313.18 ms | 324.18 ms | 189.40 ms | 0.981300 |
| e8 6+5 | 182 | 1300.07 ms | 368.78 ms | 192.40 ms | 0.997900 |

MNIST-PCA128, 5,000 vectors, 500 queries:

| lane | B | encode p50 | decode p50 | search p50 | recall@10 |
|---|---:|---:|---:|---:|---:|
| **d4 q8** | **128** | **249.07 ms** | **54.61 ms** | 47.13 ms | 0.992000 |
| e8 4+4 | 134 | 659.29 ms | 161.13 ms | 47.24 ms | 0.986000 |
| e8 6+5 | 182 | 657.42 ms | 184.09 ms | 46.88 ms | 0.998200 |

At 128D d4 q8 is **2.64-2.65x faster to encode** and **2.92-3.37x faster to
decode** than e8. The e8 134 B and 182 B lanes are tied on encode; the 134 B lane
decodes about 12% faster. Search is again within 2% and bytes-blind. d4 q8 also
beats e8 4+4 on recall at fewer bytes on both 128D corpora, so the d4 throughput
advantage is not a 64D artefact. `receipts/latency_128.json` is the unedited
output; `receipts/latency_128.py` is the reproducer.

## What this changes

* The 64 B d4 lane is the throughput choice when encode/decode time matters more
  than the last recall point. The same d4 advantage holds at 128D, where d4 q8
  also beats e8 4+4 on recall at fewer bytes.
* The 85 B lane is not faster than 93 B on encode and only marginally faster on
  decode; its case remains bytes at near-frontier recall, not speed.
* No default lane, release constant, or collection is changed. The arena report
  for the 64 B proposal still reproduces at 64 B / MSE `3.217760e-03`.

## Caveats

* Single machine, Python codec loops; the ratios are relative and should be
  re-measured on the deployment stack.
* Recall in the latency table is one data seed (7), not the three-seed frontier
  numbers; it is there to show the accuracy cost, not to replace the frontier
  threads.
* Search timing is decoded-vector flat scan; it is not a storage-bandwidth
  benchmark.
