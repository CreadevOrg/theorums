# packing-arena

A project of the monorepo: discovery threads that produce packings, coordinates or Lean
proofs for https://packingarena.pages.dev.

Threads of kind `lean-proof` need a certificate signable by GitHub; that needs a **public**
repository of a **personal** account (see docs/decisions/0001). The monorepo keeps the
canonical files; `publish` copies them into such a repository.

Adapters:

* `check.py`: the exact verifier on the payload, no Lean.
* `judge.py`: the project's judge (`lake comparator --paranoid`) on a Lean proof.
* `deposit.py`: the gate between a verified thread and a deposit. It rebuilds the contribution
  from the certificate, checks it against the live record with the arena's own code, and refuses
  where nothing can come of a send: `best.fills` (no proof is needed), `best.trivial` (nobody is
  credited), a Lean proof already on file, a thread not verified or already sent, or a
  certificate that is not about `Proof.lean` as it stands.
* `agent_submit.py`: runs the gate, then sends the contribution with the account key.
* `publish.py`: writes `cases/<id>/Proof.lean` and a certification workflow into a public repo.
* `fetch_checker.py`: the pinned judge into `vendor/packing-arena-verify`, or `--live` the
  deposit rules at `main` into `vendor/packing-arena-main`.

## Two checkouts, two purposes

The judge is pinned by commit (`verify.pins`), because a proof is judged by a known Lean and
Mathlib. The deposit gate is not: it decides from the live record and from the rules the site
publishes with, so it reads `main`.

```sh
python3 projects/packing_arena/fetch_checker.py          # the judge, pinned (judge/check)
python3 projects/packing_arena/fetch_checker.py --live   # the deposit rules, main, sparse
```

The record of a case is always read live,
`data/records/<family>/<n>.json` of `main`; `PACKING_ARENA_DATA` names a directory with
`records/` for work offline. A pinned data snapshot is older than some records, so it is never
used for a deposit.

## The deposit, step by step

```sh
python3 -m tools.theorums submit cirinpen-2-optimal          # the gate, a dry run
python3 -m tools.theorums submit cirinpen-2-optimal --send   # the same gate, then the arena
```

A dry run prints one line per check (`record`, `cert`, `sig`, `sha256`, `judge`, `axioms`,
`payload`, `arena`) and either `DRY RUN  would send …` or one `REFUSED  …` per reason, exiting 1.
`--send` needs `PA_KEY` (or `PA_KEY_FILE`), writes the answer to the receipt named in the
manifest, and sets `submit.status = "sent"`.

`--send` is never run by a session: a deposit is sent when the workflow does it, or when the user
asks for it. `labs/t002-submit-dry-run.md` is the transcript of a gate run over every thread.

## What the site decides, and what this gate adds

`packing_verify.deposits.check_contribution` is the arena's check of the payload against the
record; `tools/add_deposit.merge_contribution` is the function the site publishes a deposit with,
and the gate runs it too. On top of that, the gate refuses `best.trivial` — the record credits
nobody for an obvious construction, so a proof of it earns nothing — which is this repository's
rule, not the arena's. Both reference records (`cirinhex/2`, `cirinpen/2`) are trivial, and the
transcript shows the arena's verdict next to each refusal.
