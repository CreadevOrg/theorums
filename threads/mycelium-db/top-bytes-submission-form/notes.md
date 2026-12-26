# A delta submission form that preserves top bytes

Status: design only. No PR was opened, nothing was submitted, and no default lane changes.

## The problem

A collection encoded at `e8 6+5` may later want `6+6`. Re-encoding rewrites every code, even
though the base bits do not change. A data-only delta submission could let a store keep the base
(top) bytes of each code and append residual bits, and let an old reader decode the base prefix it
already has.

## The form

`mycelium-lane-delta-submission@1` is JSON data, not a command:

| field | meaning |
| --- | --- |
| `base_lane`, `target_lane` | the pair; the target must add residual, not change the base |
| `corpus_profile`, `corpus_hash` | the pinned corpus the prefix was measured on |
| `preserved_prefix_bytes` | how many leading bytes the form claims are unchanged |
| `prefix_sha256` | digest the store recomputes over `header||base`; never trusted from the form |
| `appendix_bits` | residual bits the target adds |
| `metrics` | the target lane's reproduced metrics |
| `refuse_reason` | non-null when the form refuses the pair |

It accepts a pair only when all of these hold:

1. `kernel`, `block`, and `dim` match;
2. `fit` and `packing` match;
3. `base_bits` match;
4. `residual_bits` does not decrease;
5. the store recomputes `prefix_sha256` on the corpus and it matches.

Everything else is a refusal with a reason. The form carries no command, path, or credential.

## The measured boundary

Pinned at `dhaupin/mycelium` `513e77ae`, `fixed-128-lg`, 16 fit vectors:

| base | target | code bytes | common prefix | preserved |
| --- | --- | ---: | ---: | --- |
| e8 6+5 | e8 6+6 | 182 -> 198 | 98 | yes, every vector |
| e8 6+5 | e8 5+6 | 182 -> 182 | 0 | no |

The 98, not 102, is the useful detail: the header carries the residual width, so the contiguous
packing shares the first 98 bytes but not the whole base. A block-framed packing (a header per
block, then base, then residual) is the open design question; it would preserve the full base and
make the prefix claim exact. That is a new layout, so it is out of scope for a data-only form on
the current packing.

`receipts/prefixes.json` is the raw measurement; `receipts/design.json` is the prototype and its
invariants.

## What would refute it

- A same-base pair on the pinned corpus whose common prefix is not stable across vectors.
- A base-changing pair that still shares the full base prefix.
- A target code whose decoded base values differ from the base lane, not only its residual.

None of those happened at this pin.

## Reproduction

```sh
PYTHONPATH=/workspace/pylibs:/workspace/mycelium python receipts/prefix_measure.py --out receipts/prefixes.json
```

## Why no PR

The form is a prototype for discussion. Landing it would need a store layout decision (block
framing) and a maintainer's call on the submission schema; neither belongs to a discovery thread.

## Block-framed layout: resolved, not needed

Reading the codec settles the earlier 98-vs-102 question. The base E8 code is 16 blocks of 49 bits
(8 * 6 + 1 sign bit) = 784 bits = **98 bytes**, and it is the contiguous prefix. The residual
(80 or 96 bytes) and a 4-byte float32 scale follow. So the form already preserves the entire base,
not part of it.

A byte-aligned block frame would round each 49-bit block to 7 bytes: 112 bytes of base. Measured:

| layout | base bytes | 6+5 total | 6+6 total |
| --- | ---: | ---: | ---: |
| contiguous (current) | 98 | 182 | 198 |
| byte-aligned block frame | 112 | 196 | 212 |

The frame costs +14 bytes per code and preserves 14 more base bytes, but those 14 are padding,
not information. Block framing only pays if the goal is to rewrite one block in place; it does not
help prefix preservation. The recommendation is to keep the contiguous layout and accept
`6+5 -> 6+6` with 98 bytes preserved.

`receipts/blockframe.json` is the measurement.
