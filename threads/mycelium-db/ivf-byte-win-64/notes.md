# E8 IVF byte win is real, matched recall is not

## Question

`e8ivf` stores 8 B int8 E8 codes. At `nlist=256` and `nprobe` 1, 2, 4, 8,
does it read fewer bytes than the flat 93 B lane at the same recall?

## Hypothesis (written before the run)

*E8 IVF reaches at least the flat lane's recall (0.9953) by `nprobe=8`, while
reading fewer code bytes per query.*

What would refute it: a recall below 0.9953 at every tested `nprobe`, which
would make the byte comparison unmatched.

## Method

SIFT-128, PCA-64, 10k train / 1k queries, seeds 7, 8, 9. The flat baseline is
`packed-residual-e8` 6+5 (93 B/code), decoded and scanned exactly. The IVF
index is `E8IVFPQIndex(dim=64, nlist=256, candidates=300,
train_sample=10000)`; `nprobe` 1, 2, 4, 8. Recall@10 is against the exact
top-10 of the 10k fitted vectors.

Two byte counts are reported:

* logical code bytes: `last_scanned * 8` (the int8 E8 code);
* q8 scan bytes: `last_scanned * 64` (the decoded q8 row the implementation
  actually scans).

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/ivf_bytes.py
```

## Numbers (mean of seeds 7/8/9)

| nprobe | recall@10 | scanned | q8 bytes/query | logical code B/query |
|---:|---:|---:|---:|---:|
| 1 | 0.3646 | 48.45 | 3,100.9 | 387.6 |
| 2 | 0.5323 | 94.79 | 6,066.7 | 758.3 |
| 4 | 0.7102 | 186.70 | 11,949.2 | 1,493.6 |
| 8 | **0.8594** | 365.55 | 23,395.0 | 2,924.4 |
| flat 93 B | **0.9953** | 10,000 | 930,000 | 930,000 |

Latency: 0.11–0.21 ms/query for IVF, 0.878 ms/query for the flat decoded scan.
The IVF path is 4–8x faster and reads 40x fewer q8 bytes, but it is 13.6
recall points short at the largest tested `nprobe`.

## Result

Refuted. No tested `nprobe` reaches the flat lane's recall, so there is no
matched-recall byte comparison. The 300-candidate rerank cap binds: at
`nprobe=8` the mean candidate count is 287–292, and recall plateaus near 0.86.
The 8 B code is genuine, but the search scans a 64 B q8 decoded row, not the
8 B code, so a code-only byte count would overstate the win.

What would have to be true: a larger candidate pool (or more probes) lifts
recall to 0.995 while the scanned bytes stay below 930 KB. That is a different
configuration than the one asked for; issue #31 item 2 remains open.

The 93 B arena report still reproduces at 93 B / MSE `1.027000e-04`.
