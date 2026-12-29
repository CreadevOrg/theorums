# Streaming add/delete: fixed codec collapses, refit recovers most

## Question

A compact codec is fitted once, then new vectors arrive. Does the fixed fit
survive a distribution-shifted add, and does an explicit refit recover it?

## Hypothesis (written before the run)

*A fixed compact codec handles a 500-vector shifted add without loss, and
deleting those vectors restores the original recall.*

What would refute it: a large recall drop after the add, or a post-delete
recall below the initial recall.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1. Two distributions, 500 vectors each, 64D, seed 3301:

* tight: `N(0, 0.05)`;
* far: `N(1.0, 0.005)`.

The compact store is `packed-residual-e8` 6+5 (93 B), `auto_flush=False`.
Two policies:

* `fit_policy="ignore"`: keep the first fit;
* `fit_policy="refit"`: refit on the combined set when the add triggers it.

Queries are 100 tight + 100 far. Recall@10 is measured through
`source="codes"` (the compressed reader path).

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/streaming.py
```

## Numbers

| policy | initial recall | mixed recall | after delete | add ms | fit generation |
|---|---:|---:|---:|---:|---:|
| ignore | 0.999 | **0.5465** | 0.999 | 17.18 | 0 |
| refit | 0.999 | **0.9670** | **0.988** | 28.30 | 1 |

The fixed codec loses **45.3 points** when the far vectors arrive: the original
scale saturates and the new codes are clipped. Refit recovers most of it
(0.967), at a 1.65x add cost. Deleting the far vectors restores the fixed-codec
recall exactly (0.999) but leaves the refit codec at **0.988** for the original
tight queries, because the refit scales are now wider than the tight data.

## What this refutes

Refutes "a fixed codec handles a shifted streaming add". The correct statement
is: a distribution-shifted add needs a refit or a per-segment codec, and a
refit can itself cost original-distribution recall after the shift is removed.

What would have to be true: the codec detects out-of-fit vectors and refits
before encoding, and the refit preserves per-segment scales or a regression
check. No code change is made here; this thread records the behavior.

## Result

Negative. Status is `abandoned` because the fixed-fit streaming claim is false.
The 93 B arena report still reproduces at 93 B / MSE `1.027000e-04`.
