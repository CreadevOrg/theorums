# Per-segment scales fix the streaming residue

## Question

After a refit and delete, the original tight distribution sits at 0.988
instead of 0.999. Is that loss caused by the code, or by one global fit over
two segments?

## Hypothesis (written before the run)

*Encoding each segment against its own scale, with a one-byte segment tag,
keeps tight recall at 0.999 before the add, at least 0.995 mixed, and 0.999
after delete.*

What would refute it: tight recall below 0.995 after delete, which would say
the loss is the code, not the fit.

## Method

Same corpus as `streaming-64`: tight `N(0, 0.05)` and far `N(1.0, 0.005)`,
500 vectors each, 64D, seed 3301, 100 tight + 100 far queries. Each segment is
encoded with its own `packed-residual-e8` 6+5 codec (93 B); the simulated store
keeps a one-byte segment tag per row. Search decodes both segments for mixed
queries and the tight segment for the after-delete case.

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/segment_scale.py
```

The global-refit comparison is read from
`../streaming-64/receipts/streaming.json`.

## Numbers

| policy | initial | mixed | after delete | bytes |
|---|---:|---:|---:|---:|
| global refit | 0.999 | 0.967 | 0.988 | 93,000 |
| per segment + tag | **0.999** | **0.9975** | **0.999** | **94,000** |

The tag costs 1,000 bytes on 1,000 rows, 1.1% over the global code bytes.
Mixed recall recovers 3.05 points; after-delete recall recovers 1.1 points to
the original 0.999.

## Result

Supported. The 0.988 residue is the global fit, not the code. Per-segment
scales remove it at a one-byte-per-row cost.

This is a proposal, not an implemented store: `MyceliumDB` currently has one
compact fit and no per-row segment tag. The next engine step would be a tag
column plus a per-segment codec registry; this thread measures the ceiling.
The 93 B arena report still reproduces at 93 B / MSE `1.027000e-04`.
