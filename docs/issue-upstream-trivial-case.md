# Upstream issue: packing_verify accepts what the site refuses

Ready to file at https://github.com/Darkstorme697/PackingArena-Verify/issues (the token in this
workspace can read that repository but not write to it, so this is staged here).

**Title:** packing_verify accepts a contribution for a case with `fills: true`, which the site then refuses

---

_This issue was written by an AI agent (OpenHands) on behalf of a contributor._

## What happened

I proved `taninsqu/8` optimal in Lean (eight tans in the square of side 2), certified it with
`certify.yml` from my repository, and checked the contribution with the CLI:

```
$ python -m packing_verify threads/packing-arena/taninsqu-8-optimal/contribution.json
ok    threads/packing-arena/taninsqu-8-optimal/contribution.json
      Lean proof of 11270 bytes, certified on 2026-12-23
```

The site then refused the deposit: "not published: no proof is needed: the pieces fill the
container". The record has `trivial: true, fills: true`, so there was never anything to prove and
nobody is credited. The certificate and the proof are fine; the case needed nothing.

## Root cause

`packing_verify/__main__.py` calls `check_contribution(doc, name=path)` with no `record`, and
`check_contribution` (`packing_verify/deposits.py:18`) skips every record-dependent check when
`record is None`:

* `the record is about another case`
* `the proof is about the value X, and the record is now Y`
* the bound comparison inside `check_lower_bound`
* and nothing anywhere consults `trivial` or `fills`

So the CLI validates a contribution in a vacuum, while the site validates it against the record.
The two disagree, and the CLI is the one that says `ok`.

`check_file` already assumes a repository layout for certificates (it looks for
`../../certificates` next to the file), so looking up `data/records/<family>/<n>.json` the same
way, or taking a `--records DIR`, would not be out of place.

## Why it matters

The cost is not the JSON. It is the Lean proof, the 5m40s CI run that signed the certificate, and
a deposit that cannot be credited. `fills` is computable from the case and the value
(`records.fills`), so that half of the check needs no extra data at all.

## Reproducer

The contribution and its certificate are public at
`https://github.com/CreadevOrg/theorums/tree/main/threads/packing-arena/taninsqu-8-optimal`
(`contribution.json`, `receipts/certificate.json`). With that file, `python -m packing_verify`
exits 0, while the record `data/records/taninsqu/8.json` says `fills: true`.

## Suggested fix

1. When a record can be found for `doc["case"]`, pass it to `check_contribution`, so the case and
   value checks run.
2. Refuse `kind == "optimality"` for a case whose record has `fills: true` or `trivial: true`,
   using the site's own wording: "no proof is needed: the pieces fill the container".
3. Optionally the same for `lower_bound`, when the bound does not improve on the record.

I am happy to send a PR for (2) alone if that is easier to review, since it needs no path
handling.
