# AVX2/FMA ADC still loses to decoded BLAS

## Question

The scalar C ADC kernel is 14.9x slower than decoded BLAS. Does a real
AVX2/FMA kernel close that gap at the same 10k-code SIFT lane?

## Hypothesis (written before the run)

*A fused AVX2 kernel that accumulates eight distances at a time beats the
37.6 ms decoded BLAS scan at 10k codes and 1k queries, with the same recall
and a distance delta inside float32 tolerance.*

What would refute it: a time above 37.6 ms, or a recall/distance difference
outside float32 tolerance.

## Method

Same corpus and lane as `adc-d4-64`: SIFT-128, PCA-64, 10k train and 1k
queries, seed 7, lane `d4.v1.d64.b4.q8.t1-hadamard-s123`. The kernel reads the
64 B q8 codes and the per-block D4 center/scale, converts eight uint8 units at
a time with `_mm256_cvtepu8_epi32`, fuses `center + scale * u` and the squared
distance with `_mm256_fmadd_ps`, and sums four accumulators.

```sh
gcc -O3 -mavx2 -mfma -fopenmp -shared -fPIC ...
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/adc_avx2.py \
  --sift /workspace/data/sift-128.hdf5 --out receipts/adc_avx2.json
```

Three repeats, median reported. The decoded baseline is the same BLAS
`q^2 + x^2 - 2qx` scan used before.

## Numbers

| path | ms | vs decoded | recall@10 |
|---|---:|---:|---:|
| scalar C (previous) | 508.82 | 14.90x slower | 0.9851 |
| AVX2, 1 thread | 93.71 | 2.49x slower | 0.9851 |
| AVX2, 4 threads | **46.09** | **1.23x slower** | 0.9851 |
| decoded BLAS | **37.57** | 1.00x | 0.9851 |

Bytes read: 640,000 for ADC versus 5,120,000 for decoded. Max distance delta
against the float64 decoded distances: 0.069, consistent with float32
accumulation; top-10 is unchanged.

## Result

Refuted. AVX2/FMA is a 5.4x improvement over scalar C, but it still loses to
decoded BLAS at 10k codes: 1.23x slower on four threads and 2.49x slower on
one. The byte win does not translate into a latency win at this size, where
the decoded matrix fits in cache and BLAS is highly tuned.

A wider AVX-512 kernel might flip the single-machine number, but it is a
different instruction-set claim and is not tested here. The answer to issue
#31 item 3 is negative for AVX2/FMA.

The arena report for the 64 B proposal still reproduces at 64 B / MSE
`3.217760e-03`.
