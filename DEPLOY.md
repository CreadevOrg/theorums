# Deploying the lab

What has to exist for the packing-arena work to run without a human in the loop, in the order it has
to exist. This file is for whoever sets it up or rebuilds it; [HUMANS.md](HUMANS.md) lists the steps
only a person can do, and [AGENTS.md](AGENTS.md) is how to work once it is up.

## The five moving parts

| part | lives where | replaced by |
| --- | --- | --- |
| the repo | `CreadevOrg/theorums`, branch `staging` | nothing - it is the source of truth |
| the container | `.this/` with `private/keystone` symlinked to `brain/packing-arena/` | nothing |
| the brain | `brain/packing-arena/{identity,scope,guidance,chain,goals,lessons,errors}.md` | nothing |
| the lanes | five OpenHands Cloud profiles, `brain/packing-arena/lanes.json` | a shift is a conversation; the profile is the identity |
| the heartbeat | one OpenHands Cloud cron automation running `tools/tick.py --apply` | any scheduler that can run a shell command |

Nothing is deployed to a server. The repo is the state, the lanes are disposable shifts, and the
heartbeat is the only long-lived process - which is why it lives in Cloud and not in a workspace.

## From zero

```sh
git clone https://github.com/CreadevOrg/theorums && cd theorums
python3 -m tools.theorums lint                      # threads are well formed
python3 tools/this_keystone.py                      # emit the keystone record from the brain
DOTTHIS=/path/to/dotthis sh tools/gate.sh           # lint + tasks + doctor + keystone content
python3 tools/lanes.py status                       # five lanes, their shifts
```

Lean, when a lane needs it: `elan` plus the pinned `PackingArena-Verify` lake project. The toolchain is
pinned by commit in every `thread.toml`; never by branch.

## The heartbeat

One automation, `theorums tick (packing-arena lanes)`, id `33ea8a31-e6e4-4b8f-ba2e-65684744dabb`,
cron `0 */6 * * *` UTC, cloning this repo at `staging`, timeout 1800s. Its whole contract:

1. `python3 tools/tick.py --apply` - observe the lanes, launch the next queued job for any lane that is
   not running, re-emit the keystone if the brain moved, run the gate, append to
   `brain/packing-arena/ticks.md`;
2. `git add -A && git commit -m "tick: rotate lanes" && git push origin staging`;
3. report three lines: lanes rotated, gate verdict, anything needing a human.

It is idempotent: the queue only shrinks under `--apply` and `lanes.json` records which job a shift is
on, so a tick that fires twice launches nothing the second time. Four runs a day is deliberate - the
tick is deterministic and does not need to be awake often, only reliably.

```sh
H=https://app.all-hands.dev/api/automation/v1; ID=33ea8a31-e6e4-4b8f-ba2e-65684744dabb
curl -s  -H "Authorization: Bearer $OPENHANDS_API_KEY" "$H/$ID"                 # inspect
curl -sX POST -H "Authorization: Bearer $OPENHANDS_API_KEY" "$H/$ID/dispatch"   # run now
curl -s  -H "Authorization: Bearer $OPENHANDS_API_KEY" "$H/$ID/runs?limit=5"    # runs
curl -sX PATCH -H "Authorization: Bearer $OPENHANDS_API_KEY" -H 'Content-Type: application/json' \
     -d '{"enabled": false}' "$H/$ID"                                           # pause
```

Cost: every run starts an agent, so four runs a day is four conversations a day. If the tick ever needs
to run more often than hourly, move it to a `script` runner plugin so it stops paying for reasoning.

## The lanes

`brain/packing-arena/lanes.json` is the roster: a profile id, the current task, the current shift, and
a one-line brief per lane. Profiles are identities and are reused forever; a conversation is a shift and
is thrown away. Never mint a profile per task.

```sh
python3 tools/lanes.py status                       # one line per lane
python3 tools/lanes.py poll                         # status + what it last said and ran
python3 tools/lanes.py watch 5                      # poll on a 2 minute cadence
python3 tools/lanes.py harvest theorums-packing-2   # the full report from a finished shift
python3 tools/lanes.py launch theorums-packing-2 "title" --prompt-file brief.txt
```

**The push mandate.** Every brief ends with: green `python3 -m tools.theorums lint` and
`creadev-tasks check tasks`, then `git push origin staging`; on a non-fast-forward, rebase-pull and push
again, never force-push; fall back to `HEAD:refs/heads/agent-openhands/<slug>`; then verify from a clean
clone that the `Proof.lean` is in the pushed tree. A proof that is not pushed does not exist - two
theorems were stranded in sandboxes before this rule.

## Failure modes seen in the field

| symptom | cause | fix |
| --- | --- | --- |
| `403 Permission to <repo> denied to <org>` | the token is repo-scoped, not account-scoped | ask the human to grant access, or deliver a patch |
| `Resource not accessible by integration` on fork | same scope issue | patch, or wait for access |
| lane `finished`, nothing on `staging` | the brief had no push mandate | send the push instruction to that conversation - its sandbox may still be `RUNNING` |
| `keystone: DRIFTED` | a lane edited the brain after the record was emitted | `python3 tools/this_keystone.py`; the tick now does this before the gate |
| `OPENHANDS_API_KEY is not set` | secrets are injected only when the command text references the key | name the key in the command |
| lane conversation returns `None` | the shift is gone from the API | rotate the profile onto a new shift |

## Stopping everything

Pause the automation (above), then leave the shifts alone: they finish or time out on their own, and
nothing they do is lost if they pushed. To stop the queue, empty `brain/packing-arena/queue.json`; to
stop a single lane, let its shift finish and do not give it a new job.
