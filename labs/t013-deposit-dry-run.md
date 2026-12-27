# T013: the deposit path, made real (a dry run over the seven staged threads)

The adapter is `tools/deposit.py`. It reads a thread, reads its case's record from the arena's
`main`, and refuses the thread where the record makes a deposit worthless:

* `best.fills`: the pieces fill the container, so the areas already prove the value; no proof is
  needed, and the arena refuses one;
* `best.trivial`: an obvious construction, and nobody is credited for it; a proof of the value
  earns nothing.

Both refusals are *this repository's* rule: the arena's own `merge_contribution` would publish a
proof into either record (T002 measured that). The rule now lives in one function,
`record_refusals` in `tools/deposit.py`, and `projects/packing_arena/deposit.py` imports it, so
`theorums submit` and `tools.deposit` refuse in the same words. What is left of a thread goes
through the project gate, which rebuilds the payload from the certificate (the certified case,
kind and value) and puts it through the arena's own `check_contribution` and
`merge_contribution`. `tools.deposit` prints that transcript and prints or writes the payload;
it sends nothing.

Three things had to change in the gate to make the path real:

1. the record is read **before** anything else, and its refusals are kept. The gate used to return
   early from the payload or certificate step and *drop* a `best.trivial` it had already found:
   `cirinoct/2` lost exactly that line;
2. `live_record` takes a record file, which is what makes the ready path testable without touching
   the live data (`--record`);
3. `inspect` takes a record already read, so a driver reads it once.

## The seven threads

All seven carry `receipts/judge.json`. Six also carry a Sigstore certificate and a
`contribution.json`; `cirinhep-2-optimal` does not — its `submit.status` is `"none"` because its
record is trivial, so beyond `best.trivial` the gate says "internal: nothing to deposit". (The
heptagon's `Proof.lean` landed on `staging` while this ran; the first cut of this transcript read
it as a draft, which is what it was when the branch was cut.)

| thread | case | record value | trivial | fills | judge receipt | axioms in the receipt | certificate |
|---|---|---|---|---|---|---|---|
| `cirincross-1-optimal` | `cirincross/1` | `sqrt(2)` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | yes |
| `cirinl-1-optimal` | `cirinl/1` | `(2+sqrt(2))/2` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | yes |
| `cirint-1-optimal` | `cirint/1` | `8/5` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | yes |
| `cirinhep-1-optimal` | `cirinhep/1` | `8s + 8sc - 16sc²` at `pi/7` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | yes |
| `cirinpen-2-optimal` | `cirinpen/2` | `sqrt(5)+2 sqrt(5-2 sqrt(5))-1` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | yes |
| `cirinoct-2-optimal` | `cirinoct/2` | `1.593793989477` | yes | no | accepted | not in the receipt | **no** |
| `cirinhep-2-optimal` | `cirinhep/2` | `-2-4c+8c²+8s+8sc-16sc²` at `pi/7` | yes | no | accepted | `propext, Classical.choice, Quot.sound` | **no** (`submit.status = "none"`) |

All seven are `best.trivial`, so **no payload is produced for any of them**: the deposit path is
real, and it is closed. That is the answer to the task, and it is the answer the arena's own
record gives.

## The dry run

```
$ python3 -m tools.deposit cirinpen-2-optimal cirinhep-2-optimal cirincross-1-optimal \
      cirinl-1-optimal cirint-1-optimal cirinhep-1-optimal cirinoct-2-optimal
== cirincross-1-optimal
record   cirincross/1 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirincross/1.json
         best = sqrt(2)  (no proof on file, trivial)
cert     receipts/cirincross-1-optimal.certificate.json: optimal cirincross/1 sqrt(2) (signed 2026-12-27, bundle 10.2 kB)
         proof CreadevOrg/theorums 7962e9b03bb6 threads/packing-arena/cirincross-1-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 d829ff3507eb (the file, 12389 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 12389 bytes, certified on 2026-12-27; optimality, record sqrt(2))
arena    merge_contribution: would publish 'proof that sqrt(2) is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
== cirinhep-1-optimal
record   cirinhep/1 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinhep/1.json
         best = 8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)  (no proof on file, trivial)
cert     receipts/cirinhep-1-optimal.certificate.json: optimal cirinhep/1 8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7) (signed 2026-12-27, bundle 10.5 kB)
         proof CreadevOrg/theorums 7962e9b03bb6 threads/packing-arena/cirinhep-1-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 fff8afddab22 (the file, 15587 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 15587 bytes, certified on 2026-12-27; optimality, record 8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7))
arena    merge_contribution: would publish 'proof that 8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7) is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
== cirinhep-2-optimal
record   cirinhep/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinhep/2.json
         best = -2-4*cos(pi/7)+8*cos(pi/7)*cos(pi/7)+8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)  (no proof on file, trivial)
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
REFUSED  the thread is internal (submit.status = none): nothing to deposit
== cirinl-1-optimal
record   cirinl/1 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinl/1.json
         best = (2+sqrt(2))/2  (no proof on file, trivial)
cert     receipts/cirinl-1-optimal.certificate.json: optimal cirinl/1 (2+sqrt(2))/2 (signed 2026-12-27, bundle 10.3 kB)
         proof CreadevOrg/theorums 7962e9b03bb6 threads/packing-arena/cirinl-1-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 b8ef51ec33d8 (the file, 10510 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 10510 bytes, certified on 2026-12-27; optimality, record (2+sqrt(2))/2)
arena    merge_contribution: would publish 'proof that (2+sqrt(2))/2 is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
== cirinoct-2-optimal
record   cirinoct/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinoct/2.json
         best = 1.593793989477  (no proof on file, trivial)
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
REFUSED  the thread proves (sqrt(2)-1)*(2+sqrt(2+sqrt(2))), and the record is now 1.593793989477
REFUSED  no certificate: neither receipts/cirinoct-2-optimal.certificate.json nor a certificate in contribution.json
== cirinpen-2-optimal
record   cirinpen/2 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinpen/2.json
         best = sqrt(5)+2*sqrt(5-2*sqrt(5))-1  (no proof on file, trivial)
cert     receipts/cirinpen-2-optimal.certificate.json: optimal cirinpen/2 sqrt(5)+2*sqrt(5-2*sqrt(5))-1 (signed 2026-12-27, bundle 10.4 kB)
         proof CreadevOrg/theorums b839db1ef414 threads/packing-arena/cirinpen-2-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 576900b23b9a (the file, 41974 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 41974 bytes, certified on 2026-12-27; optimality, record sqrt(5)+2*sqrt(5-2*sqrt(5))-1)
arena    merge_contribution: would publish 'proof that sqrt(5)+2*sqrt(5-2*sqrt(5))-1 is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing
== cirint-1-optimal
record   cirint/1 from https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirint/1.json
         best = 8/5  (no proof on file, trivial)
cert     receipts/cirint-1-optimal.certificate.json: optimal cirint/1 8/5 (signed 2026-12-27, bundle 10.3 kB)
         proof CreadevOrg/theorums 7962e9b03bb6 threads/packing-arena/cirint-1-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 6efd56221d16 (the file, 12073 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 12073 bytes, certified on 2026-12-27; optimality, record 8/5)
arena    merge_contribution: would publish 'proof that 8/5 is optimal by CreadevOrg'
REFUSED  best.trivial: an obvious construction, and nobody is credited for it; a proof of the value earns nothing

thread                       verdict  why
cirincross-1-optimal         refused  best.trivial
cirinhep-1-optimal           refused  best.trivial
cirinhep-2-optimal           refused  best.trivial
cirinl-1-optimal             refused  best.trivial
cirinoct-2-optimal           refused  best.trivial
cirinpen-2-optimal           refused  best.trivial
cirint-1-optimal             refused  best.trivial
7 thread(s), 7 refused, 0 with a payload
```

Read it by line group: `record` is the record the arena's `main` serves today; `cert`, `proof` and
`sha256` are the Sigstore certificate and the file it pins; `judge` and `axioms` are the thread's
own `receipts/judge.json`; `payload` and `arena` are the arena's own `check_contribution` and
`merge_contribution`; each `REFUSED` is a reason not to send. On the five threads whose
certificate, judge receipt and payload all agree with `Proof.lean` as it stands, the only refusal
is `best.trivial`, and `merge_contribution` says the site would publish.

`cirinoct-2-optimal` carries three refusals, and all three are true:

* `best.trivial`;
* the thread proves `(sqrt(2)-1)*(2+sqrt(2+sqrt(2)))`, and the record's value is the twelve-digit
  `1.593793989477`: `records.compare_values` puts the exact value `6.3e-13` *below* it, so the
  payload's `value` would have to be the record's text, and the certificate does not exist yet;
* it has no certificate: no certify run has happened for this thread.

`sigstore` is not installed here, so the bundle signature is not checked; the gate says so rather
than pretending.

## The ready path, on a fixture (not a deposit)

All seven are trivial, so the branch that produces a payload never runs above. It was exercised on
`cirinpen-2-optimal` with its record's `best.trivial` flag cleared — a fixture, not a record:

```sh
python3 - <<'PY'
import json, urllib.request
url = "https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/cirinpen/2.json"
rec = json.load(urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "theorums-t013"})))
rec["best"].pop("trivial", None)
open("/tmp/t013-fixture-cirinpen-2.json", "w").write(json.dumps(rec, indent=1) + "\n")
PY
python3 -m tools.deposit cirinpen-2-optimal --record /tmp/t013-fixture-cirinpen-2.json --write /tmp/t013-payloads
```

```
== cirinpen-2-optimal
record   cirinpen/2 from /tmp/t013-fixture-cirinpen-2.json
         best = sqrt(5)+2*sqrt(5-2*sqrt(5))-1  (no proof on file)
cert     receipts/cirinpen-2-optimal.certificate.json: optimal cirinpen/2 sqrt(5)+2*sqrt(5-2*sqrt(5))-1 (signed 2026-12-27, bundle 10.4 kB)
         proof CreadevOrg/theorums b839db1ef414 threads/packing-arena/cirinpen-2-optimal/Proof.lean
sig      not checked: sigstore is not installed (pip install sigstore)
         sha256 576900b23b9a (the file, 41974 bytes without comments)
judge    accepted: checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
axioms   depends on axioms: [propext, Classical.choice, Quot.sound]
payload  contribution.json is the certificate's own case, kind and value
arena    check_contribution: ok (Lean proof of 41974 bytes, certified on 2026-12-27; optimality, record sqrt(5)+2*sqrt(5-2*sqrt(5))-1)
arena    merge_contribution: would publish 'proof that sqrt(5)+2*sqrt(5-2*sqrt(5))-1 is optimal by CreadevOrg'
WROTE    /tmp/t013-payloads/cirinpen-2-optimal.contribution.json

thread                       verdict  why
cirinpen-2-optimal           payload  optimality pentagon/2
1 thread(s), 0 refused, 1 with a payload
```

The payload it wrote is identical to the thread's committed `contribution.json`
(`same payload: True`), which is the property the gate enforces: the payload is rebuilt from the
certificate, never from the manifest's memory of it. Nothing was written into the thread, and
nothing was sent.

## What was checked, and with what

* `python3 -m tools.deposit <the seven>` — the transcript above, exit 1 (refused).
* `PACKING_ARENA_CHECKER=vendor/packing-arena-main python3 -m tools.theorums check <the six with a
  payload>` — the arena's own `packing_verify` against the live data: five `ok`, and `cirinoct-2`
  "pending certificate: file well formed, Lean proof not signed yet".
* `python3 -m tools.theorums lint` — green.
* `creadev-tasks check tasks` — PASS.
* a clean `git clone --depth 1 --branch staging` of the pushed tree carries `tools/deposit.py`,
  this transcript and all seven `Proof.lean`, byte-identical to the working tree (md5 compared),
  each with its theorem exactly once and `grep -c sorry` = 0.
* No proof was re-judged and no `#print axioms` was re-run in this session: no `Proof.lean`
  changed, and this container has neither the Lean toolchain nor Mathlib (`/workspace` holds only
  `project` and `tooling`). The verdicts and axiom lists above are the ones in
  `receipts/judge.json`, written today by the lanes that compiled the files; the gate reads them
  and refuses a receipt whose axioms go beyond `propext, Classical.choice, Quot.sound`. A receipt
  that names no axioms at all (`cirinoct/2`'s) is not passed silently: the gate says it cannot
  check them.

## Not done, on purpose

Nothing was sent: no `--send`, no account key, no submission id. `submit.status` stays
`"not-submitted"` on the six and `"none"` on `cirinhep-2-optimal`. All seven records are
`best.trivial`, so there is nothing the arena would credit.

## Branch and commit

`staging`, `5560ae05e96ac083161e434b6b17ed239ffb18f7` (`5560ae0`), pushed without force after one
rebase-pull over the eight commits the other lanes landed meanwhile. The two conflicts were
generated or derived: `tasks/README.md` (regenerated with `creadev-tasks index tasks`) and
`records/keystone-packing-arena.json` (re-emitted with `python3 tools/this_keystone.py`, which had
already said `DRIFTED` at `705c80e` — nine brain files had moved under the committed record).
`tools/gate.sh`'s doctor step cannot run in this container (`/workspace/dotthis` is absent); its
other three parts — lint, `creadev-tasks check`, and `tools/this_keystone.py --verify` — were run and
are green.
