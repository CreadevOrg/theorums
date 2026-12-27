# T002: the submission path, as a dry run

The adapter is `projects/packing_arena/deposit.py`; `projects/packing_arena/agent_submit.py`
runs it and sends only what it accepts. `python3 -m tools.theorums submit <thread>` is the gate
as a dry run, `--send` is the same gate and then the arena. **Nothing was sent**: `--send` was
run once, on a thread the gate accepts, and stopped at the missing `PA_KEY` (below).

## What the arena expects, read from the arena

`FORMAT.md` section 5 and the code that publishes a deposit:

* the payload has a closed key set, `format, case, kind, value, bound, certificate, paper`,
  and `format` is `packing-arena-contribution-1` (`packing_verify/deposits.py`);
* `kind = optimality` carries `value`, the record's value written as the record writes it; the
  proof is refused if the record has changed since (`check_contribution`);
* `kind = lower_bound` carries `bound`, which must beat the bound on file *and* the area bound
  by more than 1e-6, and is refused when the best value is already proved optimal
  (`tools/add_deposit.merge_contribution`);
* `fills` is refused outright: the areas already prove the value, so no proof is needed;
* the certificate must name the same case, kind and value, and the current statement hash
  (`certificates.check_deposit`, `_check_statement`), and its Sigstore signature must be a run of
  `certify.yml@main`, on GitHub, for a public repository of a person (`check_signature`);
* `tools/add_deposit.merge_contribution` is the site's own decision function, and the gate runs
  it: a deposit it would refuse is refused here, with its wording.

Both reference records are `best.trivial: true`:

| case | record | trivial | proved | credits |
|---|---|---|---|---|
| `cirinhex/2` | `1+2/sqrt(3)` | true | absent | all null |
| `cirinpen/2` | `sqrt(5)+2*sqrt(5-2*sqrt(5))-1` | true | absent | all null |

`trivial` means "an obvious construction, for which nobody is credited" (FORMAT section 4), so a
proof of a trivial case earns nothing; that is the refusal this task asks for, and it is this
repository's rule, not the arena's. The two are shown side by side below: the gate refuses, and
`merge_contribution` says what the site would have done. Five of the eight records that carry a
`best.proved.lean` (`cirindom/1`, `cirinsqu/2`, `/3`, `/5`, `cirintri/2`) are `trivial` too, so
the divergence is not hypothetical.

## cirinpen/2, the reference thread: refused, `best.trivial`

```
$ python3 -m tools.theorums submit cirinpen-2-optimal

record   cirinpen/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinpen/2.json
         best = sqrt(5)+2*sqrt(5-2*sqrt(5))-1  (no proof on file, trivial)
cert     receipts/cirinpen-2-optimal.certificate.json: optimal cirinpen/2 sqrt(5)+2*sqrt(5-2*sqrt(5))-1 (signed 2026-12-27, bundle 10.4 kB)
         proof CreadevOrg/theorums b839db1ef414 threads/packing-arena/cirinpen-2-optimal/Proof.lean
sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
         sha256 576900b23b9a (the file, 41974 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 41974 bytes, certified on 2026-12-27; optimality, record sqrt(5)+2*sqrt(5-2*sqrt(5))-1)
arena    merge_contribution: would publish 'proof that sqrt(5)+2*sqrt(5-2*sqrt(5))-1 is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
```

The certificate is genuine (Sigstore), the judge accepted the proof, the arena's checker is
happy with the payload, and the arena would publish it. The refusal is the only reason it is not
sent.

## cirinhex/2, already proved and already sent: two refusals

```
$ python3 -m tools.theorums submit cirinhex-2-optimal

record   cirinhex/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinhex/2.json
         best = 1+2/sqrt(3)  (no proof on file, trivial)
cert     receipts/cirinhex-2-optimal.certificate.json: optimal cirinhex/2 1+2/sqrt(3) (signed 2026-12-27, bundle 10.4 kB)
         proof CreadevOrg/theorums 29e80db41532 threads/packing-arena/cirinhex-2-optimal/Proof.lean
sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
         sha256 14d0036cfe6e (the file, 19126 bytes without comments)
judge    no receipt (verify.receipt is not set); the certificate was signed for 'checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda'
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 19126 bytes, certified on 2026-12-27; optimality, record 1+2/sqrt(3))
arena    merge_contribution: would publish 'proof that 1+2/sqrt(3) is optimal by CreadevOrg'
REFUSED  already sent as submission 17594 (pending): nothing to send
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
```

`cirinhex/2` was submitted as 17594 (the receipt is in the thread) and is trivial as well. Its
`statement.lean` was the definitions without the theorem, which is why the reference shape calls
for the challenge text; that file is now the arena's own `challenge()` output, line for line.

## A thread the gate accepts: cirintan/3

```
$ python3 -m tools.theorums submit cirintan-3-optimal

record   cirintan/3 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirintan/3.json
         best = 4+sqrt(2)  (proved on paper by Yinfeng Xu)
cert     contribution.json: optimal cirintan/3 4+sqrt(2) (signed 2026-12-26, bundle 10.5 kB)
         proof CreadevOrg/theorums 8a3e28c1286d threads/packing-arena/cirintan-3-optimal/Proof.lean
sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
         sha256 61b9a4f80677 (the file, 22069 bytes without comments)
judge    no receipt (verify.receipt is not set); the certificate was signed for 'checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda'
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 22069 bytes, certified on 2026-12-26; optimality, record 4+sqrt(2))
arena    merge_contribution: would publish 'best proof that 4+sqrt(2) is optimal by CreadevOrg, was by Yinfeng Xu'
DRY RUN  would send contribution.json to https://xmdxifmetlunjegcxihx.supabase.co/rest/v1/rpc/agent_submit
```

`cirintan/3` is verified, the record is not trivial, not filled, has no Lean proof, and the
certificate names the file as it stands. The arena would credit it as the best proof of
`4+sqrt(2)`, shorter than Yinfeng Xu's. This is the shape of a deposit that goes.

## `--send` without the key

```
$ python3 -m tools.theorums submit cirintan-3-optimal --send

record   cirintan/3 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirintan/3.json
         best = 4+sqrt(2)  (proved on paper by Yinfeng Xu)
cert     contribution.json: optimal cirintan/3 4+sqrt(2) (signed 2026-12-26, bundle 10.5 kB)
         proof CreadevOrg/theorums 8a3e28c1286d threads/packing-arena/cirintan-3-optimal/Proof.lean
sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
         sha256 61b9a4f80677 (the file, 22069 bytes without comments)
judge    no receipt (verify.receipt is not set); the certificate was signed for 'checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda'
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 22069 bytes, certified on 2026-12-26; optimality, record 4+sqrt(2))
arena    merge_contribution: would publish 'best proof that 4+sqrt(2) is optimal by CreadevOrg, was by Yinfeng Xu'
set PA_KEY, or PA_KEY_FILE to a file holding it (shown once, on the account page)
```

The gate ran first, and the send stopped on the missing `PA_KEY`: an accepted thread cannot be
sent by accident, and nothing reached the arena.

## A refusal wins over a key

```
$ PA_KEY=pa_notarealkey0000000000 python3 -m tools.theorums submit cirinpen-2-optimal

record   cirinpen/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinpen/2.json
         best = sqrt(5)+2*sqrt(5-2*sqrt(5))-1  (no proof on file, trivial)
cert     receipts/cirinpen-2-optimal.certificate.json: optimal cirinpen/2 sqrt(5)+2*sqrt(5-2*sqrt(5))-1 (signed 2026-12-27, bundle 10.4 kB)
         proof CreadevOrg/theorums b839db1ef414 threads/packing-arena/cirinpen-2-optimal/Proof.lean
sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person
         sha256 576900b23b9a (the file, 41974 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 41974 bytes, certified on 2026-12-27; optimality, record sqrt(5)+2*sqrt(5-2*sqrt(5))-1)
arena    merge_contribution: would publish 'proof that sqrt(5)+2*sqrt(5-2*sqrt(5))-1 is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
```

A key in the environment does not get a refused thread past the gate: the refusal is decided
before anything is sent.

## The whole lane

`python3 -m tools.theorums submit <id>`, one per thread of kind `lean-proof`. Exit 0 is "would
send" (or an internal thread, which has nothing to deposit); 1 is a refusal.

| thread | claim | status | submission | gate | first reason |
|---|---|---|---|---|---|
| `cirincir-2-lower-bound` | lower_bound | draft | sent | refused | the thread is 'draft', not verified |
| `cirincir-2-optimal` | optimal | accepted | accepted | refused | the thread is 'accepted', not verified |
| `cirincir-3-lower-bound` | lower_bound | draft | sent | refused | the thread is 'draft', not verified |
| `cirincir-3-optimal` | optimal | accepted | accepted | refused | the thread is 'accepted', not verified |
| `cirincir-4-optimal` | optimal | verified | dry-run | refused | already sent as submission 4721 (verified): nothing to send |
| `cirincir-5-lower-bound` | lower_bound | declined | dry-run | refused | claim.value is required |
| `cirincir-5-optimal` | optimal | verified | dry-run | would send |  |
| `cirincir-6-optimal` | optimal | verified | dry-run | would send |  |
| `cirincir-7-optimal` | optimal | verified | dry-run | would send |  |
| `cirincross-1-optimal` | optimal | verified | not-submitted | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirindom-1-optimal` | optimal | accepted | accepted | refused | the thread is 'accepted', not verified |
| `cirindom-3-optimal` | optimal | verified | sent | refused | already sent as submission 12804 (pending): nothing to send |
| `cirindom-4-optimal` | optimal | verified | sent | refused | already sent as submission 12929 (pending): nothing to send |
| `cirindom-6-optimal` | optimal | verified | sent | refused | already sent as submission 12930 (pending): nothing to send |
| `cirinhep-1-optimal` | optimal | verified | not-submitted | refused | no certificate: neither receipts/cirinhep-1-optimal.certificate.json nor a certificate in contribution.json |
| `cirinhex-2-optimal` | optimal | verified | sent | refused | already sent as submission 17594 (pending): nothing to send |
| `cirinl-1-optimal` | optimal | verified | not-submitted | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirinpen-2-optimal` | optimal | verified | not-submitted | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirinsqu-2-optimal` | optimal | verified | sent | refused | already sent as submission 12269 (pending): nothing to send |
| `cirinsqu-3-optimal` | optimal | accepted | accepted | refused | the thread is 'accepted', not verified |
| `cirinsqu-5-optimal` | optimal | verified | sent | refused | already sent as submission 12270 (pending): nothing to send |
| `cirint-1-optimal` | optimal | verified | not-submitted | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirintan-1-optimal` | optimal | verified | sent | refused | already sent as submission 12292 (pending): nothing to send |
| `cirintan-2-optimal` | optimal | running | sent | refused | the thread is 'running', not verified |
| `cirintan-3-optimal` | optimal | verified | dry-run | would send |  |
| `cirintri-2-optimal` | optimal | verified | dry-run | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirintri-3-optimal` | optimal | verified | dry-run | refused | best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing |
| `cirintri-5-optimal` | optimal | verified | sent | refused | already sent as submission 12177 (pending): nothing to send |
| `cirintri-6-optimal` | optimal | verified | sent | refused | already sent as submission 12178 (pending): nothing to send |
| `squintri-7-arrangement` | arrangement | verified | none | internal |  |
| `squintri-7-lower-bound` | lower_bound | verified | sent | refused | already sent as submission 13 (pending): nothing to send |
| `squintri-7-row-bound` | lower_bound | running | none | internal |  |
| `taninsqu-8-optimal` | optimality | verified | sent | refused | already sent as submission 12 (pending): nothing to send |

Four threads would send today: `cirincir/5`, `/6`, `/7` and `cirintan/3`. The rest are refused
for a reason in the record (trivial, fills, a Lean proof already on file, a bound that follows
from another case), for the state of the thread (draft, running, accepted, already sent), or
because a certificate is missing. `cirincir/5-lower-bound` has no `claim.value` and
`cirinhep-1-optimal` has no certificate at all, so neither could be deposited as it stands.

## What the gate checks, and how to read a refusal

| line | what it is |
|---|---|
| `record` | the live record, from `data/records/<family>/<n>.json` at the arena's `main` (`PACKING_ARENA_DATA` for offline work), with `trivial`/`fills`/`proved` spelled out |
| `cert` | the certificate, its case, kind, value, date, and the proof repository, commit and path it names |
| `sig` | the Sigstore signature, when `sigstore` is installed: the site's own check |
| `sha256` | the certificate's proof hash against `Proof.lean` as it stands; a difference means the proof must be certified again |
| `judge` | the receipt named by `verify.receipt` (any of the three shapes in this repository), or the verdict the certificate itself carries |
| `axioms` | `depends on axioms: [...]` from the receipt; anything beyond `propext`, `Classical.choice`, `Quot.sound` is a refusal |
| `payload` | the rebuilt contribution against the committed `contribution.json`; they must be the same document |
| `arena` | `check_contribution` and the site's own `merge_contribution`, with its answer |
| `note` | `statement.lean` is not the arena's challenge text (a note, not a refusal: the certificate pins the statement by hash) |

Refusals, in the order they appear: `fills` (no proof is needed), `trivial` (nothing is
credited), a Lean proof already in the record, the thread not verified or already sent, the
certificate not about this case/kind/value/repository/path/file, a changed statement, a judge
refusal or a non-standard axiom, a payload that is not the certificate's own, the arena's
checker, and the arena's merge. `deposit.py`'s docstring says the same.

## Reproduce

```sh
python3 projects/packing_arena/fetch_checker.py --live   # the rules and the record, from main
pip install sigstore                                     # optional: the signature check
python3 -m tools.theorums submit cirinpen-2-optimal
python3 -m tools.theorums submit cirinhex-2-optimal
python3 -m tools.theorums submit cirintan-3-optimal
```

The live record is read at `https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/<family>/<n>.json`,
so a run on another day may differ from this one if a record has moved.

