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

Negative before the fix. Status remains `abandoned` because the original claim
"decode is total" was false and the fix is not upstream. The receipt still
reproduces the 93 B arena report; the fuzz result is the finding.
