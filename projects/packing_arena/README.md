# packing-arena

A project of the monorepo: discovery threads that produce packings, coordinates or Lean
proofs for https://packingarena.pages.dev.

Threads of kind `lean-proof` need a certificate signable by GitHub; that needs a **public**
repository of a **personal** account (see docs/decisions/0001). The monorepo keeps the
canonical files; `publish` copies them into such a repository.

Adapters:

* `check.py`: the exact verifier on the payload, no Lean.
* `judge.py`: the project's judge (`lake comparator --paranoid`) on a Lean proof.
* `agent_submit.py`: sends a contribution with the account key.
* `publish.py`: writes `cases/<id>/Proof.lean` and a certification workflow into a public repo.
* `fetch_checker.py`: clones the checker at the pinned commit into `vendor/`.
