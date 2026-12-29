# At 64D: raw queries win, recall@k ordering holds, 100k scale keeps d4 fastest

## Question

The frontier threads measure recall@10 with a raw query. Production may encode
the query, may ask for recall@1 or @100, and may run at 100k or 1M codes. Do
those facets change the lane ordering, and can three seeds resolve the
differences we report?

## Hypothesis (written before the run)

*Raw queries beat encoded queries, the 64/85/93 ordering is the same at k=1,
10 and 100, d4 stays the fastest codec at 100k codes but its recall gap widens,
and the 85-vs-93 differences are inside the three-seed confidence interval
except on the real AG News corpus.*

What would refute it: encoded queries improving recall, a k-dependent ordering
reversal, d4 losing its encode/decode speed at 100k, or a reported difference
that is smaller than its confidence interval.

## Method and pins

* `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
  0.5.1, harness 1, numpy 2.5.5, scikit-learn 1.10.0, h5py 3.16.0.
* Quality: SIFT-PCA64 10k/1k and MNIST-PCA64 5k/500, seed 7, Hadamard seed 123.
* Scale: `build_corpus(64, 101000, clusters=64, seed=3301)`, first 100k fit,
  last 1k queries.
* Lanes: d4 q8 64 B, e8 5+5 85 B, e8 6+5 93 B.
* `receipts/facets.py` produces `receipts/facets.json`; `receipts/power.py`
  produces `receipts/power.json`. No network.

## Query-side encoding

Recall@10 with raw query vs query encoded and decoded through the lane codec:

| corpus | lane | B | raw | encoded | delta |
|---|---|---:|---:|---:|---:|
| SIFT | d4 q8 | 64 | 0.985100 | 0.980700 | **-0.440 pts** |
| SIFT | e8 5+5 | 85 | 0.995900 | 0.994600 | -0.130 |
| SIFT | e8 6+5 | 93 | 0.997900 | 0.997200 | -0.070 |
| MNIST | d4 q8 | 64 | 0.992200 | 0.987200 | **-0.500** |
| MNIST | e8 5+5 | 85 | 0.996800 | 0.996600 | -0.020 |
| MNIST | e8 6+5 | 93 | 0.999400 | 0.998600 | -0.080 |

Raw query wins everywhere. The low-byte lane loses most, because its query
quantization error is largest. Encoding the query is not free and is not
recommended without a compensating latency win.

## Recall@k

| corpus | lane | B | @1 | @10 | @100 |
|---|---|---:|---:|---:|---:|
| SIFT | d4 q8 | 64 | 0.9680 | 0.9851 | 0.99031 |
| SIFT | e8 5+5 | 85 | 0.9900 | 0.9959 | 0.99660 |
| SIFT | e8 6+5 | 93 | 0.9930 | 0.9979 | 0.99856 |
| MNIST | d4 q8 | 64 | 0.9860 | 0.9922 | 0.99418 |
| MNIST | e8 5+5 | 85 | 0.9940 | 0.9968 | 0.99810 |
| MNIST | e8 6+5 | 93 | 1.0000 | 0.9994 | 0.99896 |

The ordering is stable at every k. The 93 B lane is best at @1 and @10; at
@100 the lanes compress toward the ceiling but keep their order. A single
metric choice does not reverse the frontier.

## 100k scale pilot

| lane | B | index bytes | fit ms | encode ms | decode ms | search ms | recall@10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| d4 q8 | 64 | **6.4 MB** | 86.0 | **4,385.8** | **1,089.7** | 2,150.9 | 0.9469 |
| e8 5+5 | 85 | 8.5 MB | 45.5 | 12,572.6 | 3,436.7 | 2,128.5 | 0.9799 |
| e8 6+5 | 93 | 9.3 MB | 44.9 | 12,492.8 | 3,617.1 | 1,993.4 | 0.9912 |

At 100k codes d4 is still the fastest encoder (2.9x) and decoder (3.2-3.3x),
and the smallest index. Its recall gap to 93 B widens from 1.28 points at 10k
to **4.43 points** at 100k on this harder 64-cluster corpus. The speed advantage
is not a small-corpus artefact; the accuracy cost grows with scale. This is a
pilot, not 1M codes.

## Seed power

Three-seed paired differences, 95% t-interval:

| corpus | comparison | mean diff | 95% CI | excludes zero |
|---|---|---:|---|---|
| synthetic outlier | 85 B - 93 B 6+5 | -0.000445 | [-0.006713, 0.005824] | no |
| synthetic outlier | 93 B 6+5 - 5+6 | -0.000222 | [-0.003668, 0.003224] | no |
| real AG News | 85 B - 93 B 6+5 | -0.001889 | [-0.002522, -0.001257] | **yes** |
| real AG News | 93 B 6+5 - 5+6 | +0.000611 | [0.000372, 0.000851] | **yes** |

This is the statistical reading: the synthetic near-ties are genuinely
unresolved at three seeds, while the real-corpus 0.19-point gap and the small
6+5-vs-5+6 edge are larger than their intervals. Any claim below about 0.05
points needs more seeds.

## Facet coverage

| facet | status | evidence |
|---|---|---|
| compressed-domain search | **negative** | `adc-d4-64`: exact, 8x fewer bytes, 5.4x slower in numpy |
| scale | **measured** | 100k here; 1M flat in `scale-1m-64`; 1M IVF in `ivf-1m-64` |
| query-side encoding | **measured** | this thread: raw wins everywhere |
| memory / cold start | **measured** | this thread: index bytes and fit ms at 100k |
| malformed decode | **fixed locally** | `decode-fuzz-64`: e8 residual NaN; local validation patch, not upstream |
| portability | **partial** | 224 lanes Python/Node and browser JS; WASM/ARM untested |
| statistical power | **measured** | this thread: three-seed 95% intervals |
| recall@k | **measured** | this thread: @1, @10, @100 |
| version compatibility | **measured** | `version-compat-64`: v0.5.0 bytes identical under 0.5.1 |
| streaming / updates | **negative** | `streaming-64`: fixed fit drops 45 points on a shifted add |

The negative facets are separate threads because their claims are false, not
because the measurements are weak. Portability is the only facet still
partial: 224 lanes are byte-identical in Python, Node and the browser JS module,
but WASM and ARM/x86 float determinism are not available in this environment.

## Result

Supported for query encoding, recall@k, scale and power. The three additions
are:

1. Do not encode the query unless the latency saving pays for 0.44-0.50 points
   at 64 B (less at 85/93 B).
2. The lane ordering is k-stable; report @1 and @100 alongside @10.
3. At 100k codes d4 remains the throughput/size lane, but its recall gap grows;
   the 85/93 choice is the accuracy trade, not a scale artifact.

No default lane, release constant, or collection is changed. The arena report
for the 64 B proposal still reproduces at 64 B / MSE `3.217760e-03`.
