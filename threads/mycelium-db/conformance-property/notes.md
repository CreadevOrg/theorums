# Conformance is a property, not a submission-time check

## Question

The brief says a lane that fails conformance is dead whatever its recall, and that Python and
Node must decode the same bytes. If that is checked only at submission, a divergent lane is
found after a full sweep. Can byte identity be tested as a property over the whole valid grid,
and run before measuring?

## Hypothesis (written before the run)

*For every lane in the valid grid — d4 q2..q8 and e8 base/residual 2..8, at dims 64, 128, 384,
and 768 — Python and Node produce identical code bytes, decode to identical float64, decode is
total, and a small golden set reproduces committed bytes.*

What would refute it: any lane whose Python and Node bytes differ, or whose decode differs,
throws, or returns non-finite values.

## Method

`receipts/property_conformance.py` draws `generate_specs(dim)` for each dim (56 lanes each,
224 total), fits each on a seeded corpus, encodes 8 vectors in Python, and encodes/decodes the
same vectors in the repository's own Node core (`integrations/vant/lib/mycelium-snapshot.js`,
`encodeVector`/`decodeInto`). It asserts four things per lane:

1. Python encode hex == Node encode hex,
2. Python decode == Node decode, exactly (float64),
3. decode is total: right shape and all finite,
4. Python encode is deterministic (encoded twice).

`receipts/golden.json` pins exact bytes for 7 canonical lanes; the test fails if they drift.
Pinned: mycelium `3ae1a21`, Node 22.

```sh
python receipts/property_conformance.py --mycelium <checkout> --out property_report.json
```

`projects/mycelium_db/check.py` now runs this test against the pinned checkout as part of the
thread check, so conformance is a precondition of the proposal check, not a separate step.

## Result

`224/224` lanes pass, `failures: []`, `golden_pass: true`, in ~2 s. The anchor lane
`e8.v1.d384.b8.q5.r6` (538 B, recall@10 0.99375 on fixed-384) is one of the tested lanes.

## What this supports

Byte identity and totality are properties of the whole grid, not of one submitted lane. The
golden set catches accidental drift in the codec or the Node core. Running the test inside the
check makes a divergent lane fail before its recall is ever trusted.

## Coverage

- Grid: dims 64/128/384/768; d4 base 2..8; e8 base 2..8 × residual 2..8; 56 lanes per dim.
- 8 vectors per lane, seed 7; 7 golden lanes with committed bytes.
- Control: the golden lanes and the anchor lane are inside the grid, so a broken codec fails
  the same test that passes the rest.

## Caveats

8 vectors per lane is a smoke, not a statistical test; it catches byte divergence and totality,
not rare numerical edge cases. The Node core exercised is the `vant` snapshot, the same one the
store uses; other runtimes (browser, edge) are out of scope here. Dims are the four registered
fixed profiles.

## Recommendation

Keep this as the CI gate the issue asks for: run `property_conformance.py` on every proposal
before the sweep, and commit the golden set. The remaining piece to land in mycelium itself is
the workflow wiring; that needs a PR to `dhaupin/mycelium`, which I have not opened.
