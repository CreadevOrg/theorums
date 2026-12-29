# D4 q8 ADC: exact, 8x fewer bytes, still slower in numpy

## Question

The stored-code scan thread showed that 64 B reads 31% fewer bytes than 93 B
but takes the same wall time, because the reader decodes each code to float64
before distance. Does a true code-domain ADC (lookup tables over packed units)
turn the byte saving into scan latency?

## Hypothesis (written before the run)

*A numpy D4 ADC that reads only packed bytes is faster than decoding the same
codes to float64 and scanning them.*

What would refute it: ADC slower than the decoded scan, or ADC recall different
from the decoded scan.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, numpy 2.5.5. SIFT-PCA64, 10k fit / 1k queries, seed 7, Hadamard seed
123, lane `d4.v1.d64.b4.q8`.

The codec is fitted and every fit vector is encoded. For each query:

* **ADC:** build a `(16, 4, 256)` table of squared differences from the query
  coordinate to each possible unit value, index it with the packed unit bytes,
  and sum. No float vector is materialized.
* **Decoded:** decode all codes to a `(10000, 64)` float64 matrix once, then
  compute squared distances.

Both return the same top-10; `max_distance_delta` checks the first query's
distance vector against the decoded one.

## Numbers

| metric | value |
|---|---:|
| bytes per code | 64 |
| codes | 10,000 |
| ADC bytes read | **640,000** |
| decoded bytes read | **5,120,000** |
| ADC time | **4,439.24 ms** |
| decoded time | **818.02 ms** |
| ADC / decoded | **5.427x slower** |
| ADC recall@10 | 0.9851 |
| decoded recall@10 | 0.9851 |
| max distance delta | 0.0 |

The ADC is exact: same recall, zero distance difference. It reads **8x fewer
bytes** (64 B packed vs 64 x 8 B float64). But the numpy advanced-indexing table
lookup costs 4.44 s versus 0.82 s for the decoded matrix scan.

## What this means

The byte saving is real and the code-domain formula is correct. The missing
piece is a native kernel: a compiled lookup-table scan (or a SIMD/AVX path)
could use the 8x smaller reads. In pure numpy, the indexing overhead dominates
and the byte win is not a latency win.

This is the same conclusion as the stored-code scan, now with an exact
code-domain distance rather than a decode-then-scan. It does not claim an
efficient ADC; it establishes the boundary of the current implementation.

## Native C follow-up

A scalar C kernel (`receipts/adc_kernel.c`, `gcc -O3 -shared -fPIC`) removes the
numpy indexing overhead. On the same 10k codes and 1k queries:

| scan | bytes read | time |
|---|---:|---:|
| C ADC | **640,000** | 508.82 ms |
| decoded BLAS | 5,120,000 | **34.15 ms** |
| numpy ADC | 640,000 | 4,439.24 ms |

The C kernel is exact on recall (0.9851 both) and its first-query distance
delta is 0.0156 from float32 output. It is **14.9x slower** than the decoded
BLAS scan. The earlier 818 ms decoded number was a per-query Python loop; the
BLAS matrix product is the right baseline and is much faster.

This is the important correction: at 10k codes the scan is compute-bound, not
byte-bound. The 8x smaller reads do not matter because BLAS already streams the
decoded matrix efficiently. An AVX2/FMA kernel might close the gap, but the
scalar C result does not support an efficient-ADC claim.

## Result

Negative. Status is `abandoned`: neither the numpy table lookup nor the scalar
C kernel beats the decoded BLAS scan. The receipt still reproduces the 64 B
arena report; the ADC result is the finding.
