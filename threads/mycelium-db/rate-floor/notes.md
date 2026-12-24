# A crude floor for bytes per code

## Question

"Improved recall by 0.6 points at +8 B/code" has no scale. At dimension `d`, for a target
recall@10, what is the information-theoretic minimum number of bytes per code, so a maintainer
can say "this lane is 1.7× the floor" instead of "this lane beats the previous one"?

## Hypothesis

*A crude floor — `max(log2(N/10), (d/2)·log2(var/MSE))` bits — is cheap to compute from the
corpus, never exceeded by a real lane, and places the frontier at a small multiple of it, so
the frontier has a scale.*

What would refute it: a lane whose bytes fall below the floor (ratio < 1), which would mean the
floor is wrong or the codec exploits structure the variance model misses.

## Derivation

Two terms, both deliberately crude:

1. **Cell count.** To resolve the 10-neighbour set among `N` vectors, a code must distinguish at
   least `N/10` groups, so `log2(N/10)` bits. True but weak for small `N` (2–5 bits here), and
   never the binding term.
2. **Rate–distortion reference.** For a source with per-dimension variance `var` and MSE
   distortion `D`, the Gaussian rate–distortion function is `R(D) = (d/2)·log2(var/D)` bits.
   Exact for a Gaussian source; for other sources the Shannon lower bound is at most this, so
   treat it as a *reference*, not a certified lower bound.

`floor_bits = max(cell, rd)`; `ratio = bytes·8 / floor_bits`. This is the scale the issue asks
for ("even a bound 3× off the frontier would help").

## Numbers

`receipts/floor_analysis.py` computes this for six registered profiles. Selected rows:

| profile | d | N | lane | bytes | recall@10 | floor bits | ratio |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| synthetic-64 | 64 | 128 | e8 6+5 (default) | 93 | — | 430 | 1.73 |
| synthetic-64 | 64 | 128 | d4 q8 | 64 | — | 263 | 1.95 |
| synthetic-64 | 64 | 128 | e8 4+4 | 69 | — | 223 | 2.48 |
| synthetic-64 | 64 | 128 | e8 6+6 | 101 | — | 498 | 1.62 |
| fixed-128 | 128 | 96 | e8 6+5 | 182 | 0.9917 | 781 | 1.86 |
| fixed-128 | 128 | 96 | d4 q8 | 128 | 0.9875 | 469 | 2.18 |
| fixed-128 | 128 | 96 | e8 6+6 | 198 | 1.0 | 915 | 1.73 |
| fixed-384 | 384 | 64 | e8 6+5 | 538 | 0.9938 | 1964 | 2.19 |
| fixed-384 | 384 | 64 | d4 q8 | 384 | 0.9938 | 1113 | 2.76 |
| fixed-384 | 384 | 64 | e8 4+4 | 394 | 0.9813 | 681 | 4.63 |
| fixed-768 | 768 | 48 | e8 6+5 | 1072 | 0.9917 | 3314 | 2.59 |
| fixed-768 | 768 | 48 | d4 q8 | 768 | 0.9833 | 1818 | 3.38 |
| fixed-768 | 768 | 48 | e8 4+4 | 784 | 0.9833 | 863 | 7.27 |
| digits-64 | 64 | 256 | e8 6+5 | 93 | 1.0 | 434 | 1.72 |

## Reading it

- The frontier sits at **1.6–3.4×** the floor on 64D/128D and **2.0–7.3×** at 384D/768D. It is
  not within a few percent of the floor; there is headroom, but not an order of magnitude.
- The default `6+5` is consistently the most rate-efficient *low-byte* lane (1.7× at 64D,
  1.86× at 128D), rising to 2.2–2.5× at 384D/768D.
- `d4 q8` wins on bytes but is **further** from the floor (2.2–3.4×) because its MSE is much
  higher; the rate–distortion reference rewards low distortion. "d4 wins bytes" and "d4 is less
  rate-efficient at its own distortion" are both true.
- `e8 4+4` is the least efficient (2.5–7.3×): high distortion gives a low floor while it spends
  many bytes.
- `e8 6+6` is the most rate-efficient (1.6–2.3×), at the highest residual.

## What this supports

The frontier now has a scale, and it is comparable across dimensions: a 128D lane at 1.9× and a
384D lane at 2.2× are in the same regime, while `e8 4+4` at 384D (4.6×) is clearly spending
bytes badly. That is the comparison the issue asked for.

## Coverage

- Profiles: synthetic-64, fixed-64, fixed-128, fixed-384, fixed-768, digits-64 (real).
- Lanes per profile: d4 q8; e8 4+4, 5+6, 6+5, 6+6.
- Deterministic (profile seeds only); the default `6+5` is a control in every profile.
- Adapter `floor.py` rebuilds every profile and re-runs every lane; the thread fails if any
  committed `bytes`, `floor_bits`, or `ratio` drifts.

## Caveats

- The Gaussian rate–distortion term is exact only for a Gaussian source; for clustered synthetic
  data and digits it is a reference, not a certified lower bound. Treat ratios as "distance from
  a reference", not a proven optimality gap.
- The cell-count term is weak for these small `N` and never binds.
- The floor is per-lane MSE, not a recall bound: a high-MSE lane can still reach high recall
  (d4 q8 hits 0.9938 at 384 B).
- Synthetic profiles are synthetic (the PRD says not to read them as real evidence); digits-64
  is the one real profile here.

## Recommendation

State this derivation in `labs/THEOREMS.md` and report the frontier as a ratio in sweep reports.
Landing it in mycelium needs a PR, which I have not opened.
