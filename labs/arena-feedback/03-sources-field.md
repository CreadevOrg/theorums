# Issue 3 for PackingArena-Verify: a Lean proof cannot say what it formalises

## The gap

A `packing-arena-contribution-1` payload for a Lean proof carries `case`, `kind`, `value` or
`bound`, `certificate`, and optionally `paper` — a single URL, shown and not checked. Nothing in it
distinguishes **a new proof** from **a formalisation of a published one**.

The certificate proves the Lean is correct. It cannot say that the mathematics is Xu's 1996 result
and that the contribution is its first machine-checked proof. `paper` is the only place for that, it
is a URL rather than a statement, and it is not checked, so it never reaches the record.

The three credit slots (`first_lean_proof`, `best_proof`, `lower_bound`) already separate these
kinds of credit. The payload does not, and the payload is what a reviewer reads.

## Proposal: `sources`

```json
{
  "kind": "optimality",
  "value": "2+2*sqrt(2)",
  "sources": [{"name": "Yinfeng Xu", "year": 1996}],
  "certificate": {}
}
```

* absent or empty: the proof is new mathematics;
* otherwise: the published proof that this formalises.

The record already has `best.proved: {name, date}` for exactly this, so the check is cheap: when a
record carries a `proved` attribution, a contribution claiming `optimality` should either name it in
`sources` or be marked as new. The site could then show "first Lean proof of Xu 1996" rather than
only "first Lean proof".

## Why it matters for credit

We chose `cirintan/2` *because* the mathematics is settled and only the formalisation was unclaimed.
Without `sources` the ledger cannot tell that from a deposit that settled an open case, and a reader
has to take the contributor's word for it in prose. The site's authority comes from everything being
machine-checked, so a structured field fits better than a `notes` field.

## What would refute this

If the intent is that every deposit is a new proof and formalisations are out of scope, the right fix
is the opposite: say so, and refuse a deposit whose case already has `best.proved`.
