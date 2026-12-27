#!/usr/bin/env python3
"""Cloud lanes: status, harvest, launch.

The lane map lives in brain/packing-arena/lanes.json so the ids survive a context loss.
A profile is the agent; a conversation is one shift. Never mint a profile per task.
"""
import io, json, os, sys, time, urllib.parse, urllib.request, zipfile

BASE = "https://app.all-hands.dev"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LANES = os.path.join(ROOT, "brain", "packing-arena", "lanes.json")


def api(path, method="GET", body=None):
    key = os.environ.get("OPENHANDS_API_KEY")
    if not key:
        sys.exit("OPENHANDS_API_KEY is not set")
    req = urllib.request.Request(
        BASE + path,
        data=json.dumps(body).encode() if body is not None else None,
        method=method,
        headers={"Authorization": "Bearer " + key, "Accept": "application/json",
                 "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=180) as r:
        raw = r.read().decode()
    return json.loads(raw) if raw.strip() else {}


def load():
    with open(LANES) as f:
        return json.load(f)


def save(d):
    with open(LANES, "w") as f:
        json.dump(d, f, indent=1, sort_keys=True)
        f.write("\n")


def items(resp):
    return resp if isinstance(resp, list) else resp.get("items", [])


def status():
    d = load()
    convs = [l["conversation"] for l in d["lanes"].values() if l.get("conversation")]
    by = {}
    if convs:
        q = urllib.parse.urlencode([("ids", c) for c in convs])
        by = {i["id"]: i for i in items(api("/api/v1/app-conversations?" + q))}
    for name, lane in sorted(d["lanes"].items()):
        i = by.get(lane.get("conversation"), {})
        print("%-20s %-7s %-9s %s" % (name, lane.get("task", "-"),
                                      i.get("execution_status", "-"),
                                      lane.get("conversation") or "-"))


def launch(name, title, prompt):
    d = load()
    lane = d["lanes"].get(name) or sys.exit("unknown lane " + name)
    start = api("/api/v1/app-conversations", "POST", {
        "agent_profile_id": lane["profile"],
        "selected_repository": "CreadevOrg/theorums",
        "selected_branch": "staging",
        "title": title,
        "initial_message": {"content": [{"type": "text", "text": prompt}]},
    })
    task = start.get("id")
    for _ in range(10):
        q = urllib.parse.urlencode([("ids", task)])
        for it in items(api("/api/v1/app-conversations/start-tasks?" + q)):
            if it.get("app_conversation_id"):
                lane["conversation"] = it["app_conversation_id"]
                save(d)
                print("%s -> %s" % (name, lane["conversation"]))
                print("  %s/canvas/conversations/%s" % (BASE, lane["conversation"]))
                return
        time.sleep(15)
    print("%s: start-task %s not READY yet; run `lanes.py status`" % (name, task))


def harvest(name):
    d = load()
    cid = d["lanes"][name]["conversation"]
    req = urllib.request.Request(
        "%s/api/v1/app-conversations/%s/download" % (BASE, cid),
        headers={"Authorization": "Bearer " + os.environ["OPENHANDS_API_KEY"]})
    with urllib.request.urlopen(req, timeout=300) as r:
        blob = r.read()
    z = zipfile.ZipFile(io.BytesIO(blob))
    said, did = [], []
    for n in sorted(x for x in z.namelist() if x.endswith(".json")):
        try:
            e = json.loads(z.read(n))
        except Exception:
            continue
        lm = e.get("llm_message") or {}
        if lm.get("role") == "assistant":
            text = " ".join(c.get("text", "") for c in (lm.get("content") or [])
                            if isinstance(c, dict))
            if text.strip():
                said.append((e.get("timestamp", ""), text))
        act = e.get("action") or {}
        if isinstance(act, dict) and act.get("command"):
            did.append(act["command"])
    said.sort()
    print("# %s  %s\n" % (name, cid))
    print("%d assistant message(s), %d terminal command(s)\n" % (len(said), len(did)))
    if said:
        print(said[-1][1])
    print("\n## last commands\n")
    for c in did[-8:]:
        print("  " + c.replace("\n", " ")[:140])



CACHE = "/tmp"


def trajectory(cid, refresh=False):
    """Download (once per shift) and return (assistant messages, terminal commands)."""
    cache = os.path.join(CACHE, "lane-%s.zip" % cid)
    if refresh and os.path.exists(cache):
        os.remove(cache)
    if not os.path.exists(cache):
        req = urllib.request.Request(
            "%s/api/v1/app-conversations/%s/download" % (BASE, cid),
            headers={"Authorization": "Bearer " + os.environ["OPENHANDS_API_KEY"]})
        with urllib.request.urlopen(req, timeout=300) as r:
            blob = r.read()
        with open(cache, "wb") as f:
            f.write(blob)
    z = zipfile.ZipFile(cache)
    said, did = [], []
    for n in sorted(x for x in z.namelist() if x.endswith(".json")):
        try:
            e = json.loads(z.read(n))
        except Exception:
            continue
        lm = e.get("llm_message") or {}
        if lm.get("role") == "assistant":
            text = " ".join(c.get("text", "") for c in (lm.get("content") or [])
                            if isinstance(c, dict))
            if text.strip():
                said.append((e.get("timestamp", ""), text))
        act = e.get("action") or {}
        if isinstance(act, dict) and act.get("command"):
            did.append(act["command"])
    said.sort()
    return said, did


def poll(refresh=False):
    """Observer loop: every lane, its status, what it last said, what it last ran."""
    d = load()
    convs = [l["conversation"] for l in d["lanes"].values() if l.get("conversation")]
    by = {}
    if convs:
        q = urllib.parse.urlencode([("ids", c) for c in convs])
        by = {i["id"]: i for i in items(api("/api/v1/app-conversations?" + q))}
    for name, lane in sorted(d["lanes"].items()):
        cid = lane.get("conversation")
        st = by.get(cid, {}).get("execution_status", "-")
        print("\n=== %s  [%s]  %s" % (name, st, lane.get("task", "-")))
        if not cid:
            print("  no shift yet")
            continue
        try:
            said, did = trajectory(cid, refresh)
        except Exception as e:
            print("  cannot read trajectory: %s" % e)
            continue
        print("  %d msg(s), %d cmd(s)" % (len(said), len(did)))
        if said:
            print("  said: " + said[-1][1][:260].replace("\n", " "))
        if did:
            print("  ran:  " + did[-1].replace("\n", " ")[:160])

if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__ + "\ncommands: status | harvest <lane> | launch <lane> <title> --prompt-file <f>")
    cmd = sys.argv[1]
    if cmd == "status":
        status()
    elif cmd == "poll":
        poll()
    elif cmd == "watch":
        rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 5
        for r in range(rounds):
            print("\n##### round %d/%d" % (r + 1, rounds))
            poll(refresh=True)
            if r + 1 < rounds:
                time.sleep(120)
    elif cmd == "harvest":
        harvest(sys.argv[2])
    elif cmd == "launch":
        launch(sys.argv[2], sys.argv[3], open(sys.argv[sys.argv.index("--prompt-file") + 1]).read())
    else:
        sys.exit("unknown command " + cmd)
