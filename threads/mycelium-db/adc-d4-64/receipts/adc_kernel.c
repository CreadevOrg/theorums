#include <stdint.h>
#include <stddef.h>
void adc_scan(const uint8_t *codes, const double *center, const double *scale,
              const double *queries, int n, int q, float *out) {
    for (int qi = 0; qi < q; ++qi) {
        const double *query = queries + (size_t)qi * 64;
        for (int i = 0; i < n; ++i) {
            const uint8_t *code = codes + (size_t)i * 64;
            double sum = 0.0;
            for (int b = 0; b < 16; ++b) {
                double s = scale[b];
                const double *c = center + b * 4;
                for (int k = 0; k < 4; ++k) {
                    int u = (int)code[b * 4 + k] - 128;
                    double v = c[k] + s * (double)u;
                    double d = query[b * 4 + k] - v;
                    sum += d * d;
                }
            }
            out[(size_t)qi * n + i] = (float)sum;
        }
    }
}
