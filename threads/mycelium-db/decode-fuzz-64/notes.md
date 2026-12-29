# E8 residual decode is not total for arbitrary bytes

## Question

Conformance tests feed valid codes. What happens when a caller feeds a
valid-length but arbitrary byte string to `decode`? A decoder that returns
NaN/Inf is a downstream hazard: distances become NaN, rankings silently
degrade, and a malformed store row can poison a query.

## Hypothesis (written before the run)

*All three 64D lanes reject wrong lengths and decode any valid-length byte
string to finite values.*

What would refute it: a valid-length payload that decodes to non-finite values,
or a length error that does not raise.

## Method

Pinned `dhaupin/mycelium` at `02fe1fe97a5ca4a66db5c35f3c77fb668121355b`, code
0.5.1, numpy 2.5.5. The codec is fitted on `build_corpus(64, 64, clusters=8,
seed=3301)`; then:

* empty, `nbytes-1`, `nbytes+1`, all-zero, and all-ones payloads;
* 200 uniform random byte strings of exactly `nbytes`.

`receipts/fuzz.json` is extracted from the `malformed` section of
`../lane-facets-64/receipts/facets.json`; the reproducer is
`../lane-facets-64/receipts/facets.py`.

## Numbers

| lane | B | empty/short/long | all-zero | all-ones | random non-finite |
|---|---:|---|---|---|---:|
| d4 q8 | 64 | ValueError | finite | finite | 0/200 |
| e8 5+5 | 85 | ValueError | finite | **non-finite** | 0/200 |
| e8 6+5 | 93 | ValueError | finite | **non-finite** | **1/200** |

The length checks pass: all three lanes raise `ValueError` for empty, short and
long payloads. The all-zero payload is finite. The all-ones payload is finite
for d4 but non-finite for both e8 residual lanes. One of 200 random 93 B
payloads also decoded to a non-finite value; none of the 85 B or 64 B random
payloads did in this sample.

## Why it happens

`PackedResidualE8Codec` stores a per-vector residual scale as four raw float32
bytes at the end of the code. `decode` reads those bytes with
`view(np.float32)` and does not reject NaN/Inf. Any byte pattern with an
exponent of all ones is a NaN/Inf scale, and the reconstructed residual is then
non-finite. D4 has no per-code float scale, so it is not exposed.

This is a fail-closed gap, not a recall result: the decoder is total for valid
codes, but not for arbitrary bytes. It also means a corrupted store row can
turn a query's distances into NaN rather than raising.

## What this refutes

Refutes the hypothesis that all three lanes decode arbitrary valid-length bytes
to finite values. The correct statement is: wrong lengths fail closed; valid
lengths do not.

What would have to be true for the hypothesis: `decode` validates the scale
bytes (`np.isfinite`) and raises `ValueError` for non-finite scale or output,
or the store validates codes before decoding. No code change is made here; this
thread records the gap and the reproducer.

## Local fix candidate (not submitted)

The local working tree now validates the residual scale and the decoded result
in `PackedResidualE8Codec` and the shared residual base in `codec_hp.py`. The
post-fix fuzz receipt is `receipts/fixed.json`:

* all-ones payloads raise `ValueError` on 85 B and 93 B;
* 200 random payloads produce **0 non-finite** values on all three lanes;
* the 31 codec tests in `test_error_bound_certification.py`,
  `test_0_5_codec_hp_node.py`, `test_fit_lifecycle.py`, and
  `test_portable4.py` pass.

The change is **local only**: it is not committed, not pushed, and no
`dhaupin/mycelium` PR is open. The exact diff is
`receipts/decode-finite-validation.patch`. A maintainer should review the
validation cost and decide whether to make it upstream.

## Result

Negative before the fix. After the local patch the confirmation claim is
`verified`: all-ones and `decode_batch` raise, random non-finite is zero, and
the store rejects a corrupted row at open or `verify()`. The fix is not
upstream, so the release still carries the gap; issue #330 tracks it. The
receipt still reproduces the 93 B arena report.

## Follow-up: confirmation after 0.5.1 (issue #31, item 1)

The published 0.5.1 wheel still has the gap; upstream issue
`dhaupin/mycelium#330` is open. The local patch was extended to `db.verify()`
so a corrupted compact code is rejected instead of returning `ok`.

`receipts/native_fuzz.py` re-runs the same corpus and seed
(`build_corpus(64, 64, clusters=8, seed=3301)`), 200 random payloads per lane,
plus `b"\xff" * nbytes`, `decode_batch`, a corrupted portable snapshot, and a
corrupted in-memory row.

| lane | B | all-ones | batch all-ones | random non-finite |
|---|---:|---|---|---:|
| d4 q8 | 64 | finite (no scale) | finite | 0/200 |
| e8 5+5 | 85 | **ValueError** | **ValueError** | 0/200 |
| e8 6+5 | 93 | **ValueError** | **ValueError** | 0/200 (1 raised) |

A corrupted 109 B row in a portable snapshot raises at
`MyceliumDB.open_portable` with `ValueError: residual scale must be finite`;
after a clean open, replacing row 0 with `b"\xff" * 109` makes
`verify()` raise `compact code for 'k0' is invalid: residual scale must be
finite`. Both are fail-closed.

Native coverage is now executed. The published `mycelium-db-native` 0.5.1
wheel is installed under `/workspace/pylibs` (not `/tmp` or `$HOME`). With
`MYCELIUM_NATIVE=on`, all 41 native-bridge tests pass. Re-running this receipt
under `on` and `shadow` gives the same table: all-ones and `decode_batch` raise
on the two e8 lanes, random non-finite is zero, and the d4 lane stays finite.
The targeted codec/portability suite is `72 passed` in shadow mode, so native
and Python agree on the checked paths.

## Full native suite

After installing the wheel into the venv as well as `/workspace/pylibs`, the
whole suite was run three ways:

| Mode | Result |
| --- | --- |
| `on` | **4871 passed, 21 skipped** |
| `shadow`, WAL test file ignored | **4850 passed, 21 skipped** |
| `shadow`, whole suite | 4862 passed, **17 failed**, 13 skipped |

All 17 shadow failures are in `tests/test_wal_native.py`, and all are the same
non-vacuity assertion: `wal._native_frame` deliberately returns `None` in
shadow mode so the Python frame is kept. There were no byte or float mismatches.
The WAL test file asserts the native frame is present, so it is an `on`-mode
test, not a shadow test.

The installed wheel also gives the expected codec speedup on the 1000 x 64
benchmark: e8 6+5 encode **125.0 → 6.7 µs** (18.7x), decode **40.7 → 5.4 µs**
(7.5x), snapshot decode **0.555 → 0.311 ms** (1.8x), and e8pq ANN **216.8 →
131.7 µs** (1.6x). Raw output: `receipts/native_bench.json`.
