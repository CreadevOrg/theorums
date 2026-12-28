#!/usr/bin/env python3
"""One orchestration cycle. Observe, delegate, reconcile. Safe by default.

    python3 tools/tick.py            # plan only: what it would do
    python3 tools/tick.py --apply    # rotate idle lanes onto the queued jobs

Any trigger can call this: a shell loop, `vant cron`, or an OpenHands Cloud automation.
The tick is idempotent - it reads lanes.json and queue.json, and writes both - so a
heartbeat that fires twice in a row delegates nothing the second time.
"""
import json, os, subprocess, sys
from datetime import datetime, timezone

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import lanes as L

ROOT = L.ROOT
QUEUE = os.path.join(ROOT, "brain", "packing-arena", "queue.json")
LOG = os.path.join(ROOT, "brain", "packing-arena", "ticks.md")


def q_load():
    with open(QUEUE) as f:
        return json.load(f)


def q_save(q):
    with open(QUEUE, "w") as f:
        json.dump(q, f, indent=1)
        f.write("\n")


def gate():
    # A lane that edited the brain leaves the keystone record stale, and a heartbeat that
    # reports red every tick is noise. Re-emit first: it is deterministic and idempotent.
    subprocess.run([sys.executable, "tools/this_keystone.py"], cwd=ROOT,
                   capture_output=True, timeout=120)
    try:
        out = subprocess.run(["sh", "tools/gate.sh"], cwd=ROOT, capture_output=True,
                             text=True, timeout=600)
        tail = [l for l in (out.stdout + out.stderr).strip().splitlines() if l.strip()][-4:]
        return out.returncode == 0, tail
    except Exception as e:
        return False, [str(e)]


def main(apply):
    d, q = L.load(), q_load()
    convs = [l["conversation"] for l in d["lanes"].values() if l.get("conversation")]
    by = {}
    if convs:
        import urllib.parse
        ids = urllib.parse.urlencode([("ids", c) for c in convs])
        by = {i["id"]: i for i in L.items(L.api("/api/v1/app-conversations?" + ids))}
    lines = ["- %s tick" % datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")]
    moved = 0
    taken = set()
    for job in list(q["jobs"]):
        name = job["lane"]
        lane = d["lanes"].get(name)
        if not lane:
            continue
        if name in taken:
            continue
        st = by.get(lane.get("conversation"), {}).get("execution_status", "none")
        if st == "running":
            lines.append("  %s running %s on %s" % (name, lane.get("task"), (lane.get("conversation") or "")[:8]))
            continue
        # the lane's shift for this job is not running: rotate it
        lines.append("  %s %s IDLE (%s) -> new shift" % (name, job["id"], st))
        if apply:
            L.launch(name, job["title"], job["prompt"] + PUSH)
            taken.add(name)
            d["lanes"][name]["task"] = job["id"]
            L.save(d)
            q["jobs"] = [j for j in q["jobs"] if j.get("id") != job["id"]]
            q_save(q)
            moved += 1
    ok, tail = gate()
    lines.append("  gate: %s %s" % ("green" if ok else "RED", " | ".join(tail[-2:])))
    block = "\n".join(lines) + "\n"
    if not os.path.exists(LOG):
        with open(LOG, "w") as f:
            f.write("# ticks\n\nOperational telemetry, one block per orchestration cycle.\n\n")
    with open(LOG, "a") as f:
        f.write(block)
    print(block)
    print("shift(s) launched:", moved, "(apply)" if apply else "(plan only)")


PUSH = (" MANDATORY: green `python3 -m tools.theorums lint` and `creadev-tasks check tasks`, then "
        "`git push origin staging`; rebase-pull on refusal, never force-push; fall back to "
        "`HEAD:refs/heads/agent-openhands/<slug>`. Verify from a clean clone that Proof.lean is in the "
        "pushed tree, then append to tasks/log/<date>.md and the thread's notes.md: what closed, the "
        "`#print axioms` line, the judge result, branch and commit sha.")

if __name__ == "__main__":
    main("--apply" in sys.argv)
