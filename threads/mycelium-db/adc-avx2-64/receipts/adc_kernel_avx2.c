#include <immintrin.h>
#include <stdint.h>
#include <stddef.h>

static inline float hsum256(__m256 v) {
    __m128 lo = _mm256_castps256_ps128(v);
    __m128 hi = _mm256_extractf128_ps(v, 1);
    __m128 sum = _mm_add_ps(lo, hi);
    sum = _mm_hadd_ps(sum, sum);
    sum = _mm_hadd_ps(sum, sum);
    return _mm_cvtss_f32(sum);
}

static inline void scan_one(const uint8_t *codes, const float *center,
                            const float *scale, const float *query, int n,
                            float *out) {
    const __m256 bias = _mm256_set1_ps(128.0f);
    __m256 qv[8];
    for (int b = 0; b < 8; ++b) {
        qv[b] = _mm256_loadu_ps(query + b * 8);
    }
    for (int i = 0; i < n; ++i) {
        const uint8_t *code = codes + (size_t)i * 64;
        __m256 acc0 = _mm256_setzero_ps();
        __m256 acc1 = _mm256_setzero_ps();
        __m256 acc2 = _mm256_setzero_ps();
        __m256 acc3 = _mm256_setzero_ps();
        for (int b = 0; b < 8; ++b) {
            __m128i raw = _mm_loadl_epi64((const __m128i *)(code + b * 8));
            __m256i ints = _mm256_cvtepu8_epi32(raw);
            __m256 u = _mm256_sub_ps(_mm256_cvtepi32_ps(ints), bias);
            __m256 c = _mm256_loadu_ps(center + b * 8);
            __m256 s = _mm256_set_m128(
                _mm_set1_ps(scale[2 * b + 1]), _mm_set1_ps(scale[2 * b]));
            __m256 v = _mm256_fmadd_ps(s, u, c);
            __m256 d = _mm256_sub_ps(qv[b], v);
            if ((b & 3) == 0) acc0 = _mm256_fmadd_ps(d, d, acc0);
            else if ((b & 3) == 1) acc1 = _mm256_fmadd_ps(d, d, acc1);
            else if ((b & 3) == 2) acc2 = _mm256_fmadd_ps(d, d, acc2);
            else acc3 = _mm256_fmadd_ps(d, d, acc3);
        }
        __m256 total = _mm256_add_ps(_mm256_add_ps(acc0, acc1),
                                     _mm256_add_ps(acc2, acc3));
        out[i] = hsum256(total);
    }
}

void adc_scan_avx2(const uint8_t *codes, const float *center, const float *scale,
                   const float *queries, int n, int q, float *out) {
    for (int qi = 0; qi < q; ++qi) {
        scan_one(codes, center, scale, queries + (size_t)qi * 64, n,
                 out + (size_t)qi * n);
    }
}

void adc_scan_avx2_omp(const uint8_t *codes, const float *center,
                       const float *scale, const float *queries, int n, int q,
                       float *out) {
#pragma omp parallel for schedule(static)
    for (int qi = 0; qi < q; ++qi) {
        scan_one(codes, center, scale, queries + (size_t)qi * 64, n,
                 out + (size_t)qi * n);
    }
}
