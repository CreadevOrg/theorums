# 0001: a certificate needs a public repository of a personal account

## Decision

The monorepo stays private. Lean proofs for Packing Arena are published from a **public**
repository owned by a **personal** account (`CreadevOrg`, which GitHub reports as
`type: User`), and the certificate and the submission answer are copied back into the
thread's `receipts/`.

## Why

`certify.yml` of the checker runs only when `github.event.repository.owner.type == 'User'`,
and the signature is accepted only with the OIDC policy
`OIDCSourceRepositoryVisibility("public")` (`packing_verify/certificates.py`, in
`check_signature`). So an organization-owned repository is refused twice, and a private one
is refused once.

The credit for a proof goes to the GitHub account that owns the repository that ran the
workflow.

## Alternatives

* Make `theorums` public. Simplest, but publishes every thread, including drafts.
* A public repository per project, e.g. `packing-arena-proofs`, one folder per case: chosen.
  `publish` copies `cases/<id>/Proof.lean` and a workflow per case; a run per case is enough.

## Update, 2026-12-23

`theorums` was made public, and `CreadevOrg` is a user account, so the certification workflow
can run in this repository directly. Threads now keep their proof in place and carry one
workflow per case, `.github/workflows/certify-<thread-id>.yml`; `publish` stays useful only
for a case that must be certified from another repository.
