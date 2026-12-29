# v0.5.0 -> 0.5.1: byte-identical 64D codes

## Question

Does a store written by the previous release decode under the current codec,
and does the current encoder produce the same bytes for the same corpus?

## Method

Pinned `dhaupin/mycelium` at `v0.5.0` (`9fbcb597`) and current `0.5.1`
(`02fe1fe97a5ca4a66db5c35f3c77fb668121355b`). The corpus is
`build_corpus(64, 256, clusters=8, seed=3301)`, sha256
`f4c5b232bf89346cf21d63f8a7d205eab9f1d83510d4f417675c59b39d92faef`.
Three lanes: d4 q8 64 B, e8 5+5 85 B, e8 6+5 93 B.

```sh
git worktree add /tmp/mycelium-v050 v0.5.0
PYTHONPATH=/tmp/mycelium-v050:/workspace/pylibs .venv/bin/python receipts/encode_old.py receipts/old_codes.json
PYTHONPATH=/workspace/pylibs:/workspace/mycelium .venv/bin/python receipts/decode_current.py
```

The old encoder writes base64 codes. The current decoder re-encodes the same
corpus, compares bytes, decodes the old bytes, and compares decoded vectors.

## Numbers

| lane | B | byte-identical | mismatch | old decode finite | max decode delta |
|---|---:|---:|---:|---|---:|
| d4 q8 | 64 | 256/256 | 0 | yes | 0.0 |
| e8 5+5 | 85 | 256/256 | 0 | yes | 0.0 |
| e8 6+5 | 93 | 256/256 | 0 | yes | 0.0 |

## Result

Supported for v0.5.0 -> 0.5.1 on these three lanes: the codec is byte- and
decode-compatible. This is not a guarantee for older tags or a future
format-breaking change; no older snapshot is pinned here.

The arena report for the 93 B proposal still reproduces at 93 B / MSE
`1.027000e-04`.
