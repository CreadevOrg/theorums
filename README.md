# theorums

A monorepo for discoveries. Each discovery is a **thread**: a folder with a manifest, its
artefacts and its receipts, small enough to be reviewed on its own and regular enough to be
checked and submitted by machine.

```
threads/<project>/<thread-id>/     one discovery
  thread.toml                      what it claims, how it is checked, how it is submitted
  ...                              proof, payload, proposal
  receipts/                        verdicts, certificates, submission answers
projects/<project>/                adapters that check and submit a project's threads
tools/theorums.py                  lint | check | verify | submit | publish | status
docs/decisions/                    why the repository is shaped this way
```

## Commands

```sh
python3 -m tools.theorums lint                        # manifests, files, secrets, payloads
python3 -m tools.theorums check                       # cheap project checks, no Lean
python3 -m tools.theorums verify taninsqu-8-optimal   # heavy check (Lean comparator)
python3 -m tools.theorums submit taninsqu-8-optimal   # dry run; --send to send
python3 -m tools.theorums status
```

`lint` is the gate for every change: it refuses a thread without a check, a pin, a receipt
path, or with a key in a file.

## The lab

The repository is also a lab: the circle families are proved by five reusable cloud lanes, driven by a
queue and a heartbeat, with the crew's memory versioned in `brain/` and declared in a `.this` container.

- **[AGENTS.md](AGENTS.md)** - how to work here: threads, the arena rules, the Lean traps.
- **[DEPLOY.md](DEPLOY.md)** - how the lab is deployed: container, brain, lanes, heartbeat, failure modes.
- **[HUMANS.md](HUMANS.md)** - onboarding, and the gated steps only a person can do.
- **`tools/gate.sh`** - the one command that checks everything; **`tools/lanes.py`** - the team;
  **`tools/tick.py`** - one orchestration cycle.

```sh
sh tools/gate.sh                  # lint + tasks + .this doctor + keystone content
python3 tools/lanes.py status     # the five lanes
python3 tools/tick.py --apply     # observe, rotate idle lanes, run the gate
```

## A thread

```toml
id = "taninsqu-8-optimal"
project = "packing-arena"
kind = "lean-proof"            # lean-proof | packing | codec-proposal | theorem
status = "verified"            # draft | running | verified | submitted | accepted | declined

[claim]                        # what is claimed, in the language of the project
family = "taninsqu"
case = { piece = "tan", container = "square", n = 8 }
kind = "optimality"
value = "2"

[verify]                       # how to check it, at which pinned tool
adapter = "judge"
proofs = ["Proof.lean"]
pins = { repo = "...", commit = "...", toolchain = "..." }

[submit]                       # where it would go, and with which variable, never which key
adapter = "agent_submit"
payload = "contribution.json"
credential_env = "PA_KEY"
public_repo = "CreadevOrg/packing-arena-proofs"
status = "not-submitted"
```

The cheap checks run on every push (`check`, the exact verifier on payloads). The heavy ones
(`verify`, Lean) run where the toolchain is installed. Nothing is sent unless a person asks
for it.

## Constraint worth knowing first

Packing Arena signs a certificate only for a run on a **public** repository of a **personal**
account (docs/decisions/0001). This repository is public and `CreadevOrg` is a user account,
so the certification workflow runs here, one per case
(`.github/workflows/certify-<thread>.yml`); its artifact is pasted into the thread's payload
and the answer is kept in `receipts/`.
