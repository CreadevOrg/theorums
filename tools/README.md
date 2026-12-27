# tools

The lab's own machinery, so the next session inherits a loop instead of a habit.

- `lanes.py status` — one line per lane: task, execution status, conversation id.
- `lanes.py poll` — the observer pass: status plus what each lane last said and last ran.
- `lanes.py watch [rounds]` — `poll` on a 2 minute cadence, re-downloading each shift's trajectory.
- `lanes.py harvest <lane>` — the full report from one finished shift.
- `lanes.py launch <lane> <title> --prompt-file <f>` — one shift on an existing profile. Profiles are
  identities and are reused; a conversation is a shift and is disposable.
- `gate.sh` — thread lint + `creadev-tasks check` + `.this` doctor + keystone content, one command.
- `this_keystone.py` — emit or `--verify` the `.this` keystone record for the brain.

## The operating loop

1. **Observe.** `poll` every couple of minutes; a lane is idle when it is `finished` or has gone quiet.
2. **Delegate.** A finished lane is rotated onto the next queued case **in a new shift on the same
   profile** — never a new agent. Every brief carries the push mandate.
3. **Reconcile.** Harvest the shift, check `origin/staging` from a clean clone, run `gate.sh`, and only
   then mark the task done.
4. **Never let a lane idle for a poll cycle with work queued.** Three lanes proved theorems tonight and
   the only reason both artifacts survived is that the push mandate caught them in time.
