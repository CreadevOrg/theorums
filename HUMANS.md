# For humans

The parts of this lab that a person has to do, and the parts a person should not touch. The
machine handles the loop ([DEPLOY.md](DEPLOY.md)); this file is the hand on the switch.

## Onboard in twenty minutes

1. [README.md](README.md) for the shape of the repo.
2. [AGENTS.md](AGENTS.md) for the rules of working in it - especially the arena rules: `trivial`, `fills`
   and `proved` decide whether a case is claimable before any proof is written.
3. `brain/packing-arena/identity.md` and `scope.md`: who the crew is and what is in bounds.
4. Run the gate: `sh tools/gate.sh` - lint, task store, container, keystone. If it is green you are
   looking at a healthy lab.
5. `python3 tools/lanes.py status` - five lanes and what each is doing.
6. [DEPLOY.md](DEPLOY.md) when you need to rebuild any of it.

## Gated steps only you can do

| step | why the agent cannot | do this | you will know it worked when |
| --- | --- | --- | --- |
| Grant repo access to the integration | pushes and forks fail with `403 ... denied to <org>`; the token is scoped to what an app installed on, not to the account | install the GitHub app on `dhaupin/.this`, `dhaupin/vant`, `dhaupin/mycelium*` as needed | `git push` to a branch succeeds |
| Authorise or create the heartbeat | the automation spends your tokens on your account | it exists today as `33ea8a31-...`; re-create with `POST /api/automation/v1/preset/prompt` if lost | `GET .../{id}` returns `enabled: true` and `runs` shows `COMPLETED` |
| Decide what a needle is worth | taste, and the research bet | read `brain/packing-arena/scope.md`, move jobs in `queue.json` | a lane is working the case you picked |
| Approve a live submission | it is an irreversible claim under an identity, and it can carry credit | `python3 -m tools.theorums submit <thread>` (dry run first), then `--send` yourself | a receipt lands in `threads/<id>/receipts/` |
| Rotate secrets | values must never pass through a conversation | set them in the OpenHands secret store, never in a file | `gate.sh` still green and the lane can still push |
| Own the spec decisions | `.this` has one owner by design, and a spec with a committee produces two specs | read the open issues, decide, close with the reason | a declined proposal is documented, not forgotten |

## Invariants, do not break these

- **Never force-push.** `staging` is shared by every lane; a rewrite loses someone's shift. Rebase-pull.
- **Never push to someone else's repo** unless they asked. Deliver a patch instead.
- **Keep the brain in the repo**, not in a sandbox: `brain/` is what survives a dead conversation.
- **`.this` must keep passing**: `node <dotthis>/scripts/doctor.cjs .this` prints `DOCTOR: PASS
  (0 refusals)`. If it does not, fix the tree rather than the doctor.
- **One lane on the tight rows, the rest on needles.** Ten thousand trivial proofs are a portfolio; five
  lanes grinding them is a hobby.
- **No secrets in the repo.** Reference them by name; the gate refuses a key-shaped string.

## When something is wrong

| what you see | first move |
| --- | --- |
| gate red | read the last line: lint, task store, doctor and keystone each say which one |
| lanes idle, queue full | `python3 tools/tick.py --apply`; the heartbeat does this every six hours |
| lanes idle, queue empty | the queue is the plan: add jobs to `brain/packing-arena/queue.json` |
| a lane claims a theorem that is not on `staging` | it did not push; send the push instruction to its conversation, its sandbox may still be alive |
| a proof looks too good | check `#print axioms` and the judge receipt; `native_decide` and `sorry` are refusals |
| an automation run failed | `GET /api/automation/v1/{id}/runs?limit=5`, then re-dispatch once |

## What this is worth, in one sentence

The machine's job is to keep the loop honest; your job is to decide which loop is worth running.
