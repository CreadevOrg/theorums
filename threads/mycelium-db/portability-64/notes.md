# Browser JS path: 224 lanes, 1,568 checks

## Question

The codec is already byte-identical between Python and Node's native codec.
Does the browser JavaScript module the `/lab` page uses also reproduce Python
codes and decoded bytes across the full LaneSpec grid?

## Hypothesis (written before the run)

*The browser JS lane codec matches Python encode bytes and decoded float32
bytes for every generated LaneSpec at 64, 128, 384 and 768 dimensions.*

What would refute it: any code-byte mismatch, any decoded-byte mismatch, or a
runtime that cannot load the module.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1. The generator is the repository's own grid: 16 fit vectors and 2 probes
per dimension, seed 20261215, `generate_specs(dim)` for dims 64/128/384/768.
Python fits each lane and records code bytes and decoded float32 bytes. Node
runs `experiments/lane_browser_conformance.mjs`, which imports
`web/public/js/lane-codec.mjs` and checks encode, deterministic re-encode, and
decode against those expectations.

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/browser_grid.py
```

## Numbers

| dims | cases | probes | checks | passed | failed |
|---|---:|---:|---:|---:|---:|
| 64, 128, 384, 768 | 224 | 448 | 1,568 | **1,568** | 0 |

By kernel: d4 28 cases, e8 196 cases.

## Result

Supported for the browser JS module under Node: no mismatch in 1,568 checks.
This is the same module the `/lab` page imports, so the browser code path is
covered at the codec level.

Not covered: a real browser DOM, WASM exports, and ARM/x86 float determinism.
No WASM build is present in this workspace, so the Rust/WASM conformance path
cannot be run here. The portability facet is therefore strong for JS and still
partial for WASM/ARM.

The arena report for the 64 B proposal still reproduces at 64 B / MSE
`3.217760e-03`.
