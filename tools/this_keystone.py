#!/usr/bin/env python3
"""Emit or verify a .this `keystone` record for brain/packing-arena.

The kind proposed in dhaupin/.this#42, exercised on a real tree. The hash rule is the one
the schema states: payload.sha256 over `path\0sha256\n` for each file in path order.
"""
import hashlib, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BRAIN = os.path.join(ROOT, "brain", "packing-arena")
RECORD = os.path.join(ROOT, "records", "keystone-packing-arena.json")


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def files():
    return [{"path": n, "sha256": sha(os.path.join(BRAIN, n))}
            for n in sorted(os.listdir(BRAIN)) if n.endswith(".md")]


def digest(fs):
    return hashlib.sha256("".join("%s\0%s\n" % (f["path"], f["sha256"]) for f in fs).encode()).hexdigest()


def main(verify):
    fs = files()
    if verify:
        with open(RECORD) as f:
            rec = json.load(f)
        want = [{"path": x["path"], "sha256": x["sha256"]} for x in rec["meta"]["files"]]
        ok = want == fs and rec["payload"]["sha256"] == digest(fs)
        print("keystone: %s (%d file(s))" % ("CONTENT" if ok else "DRIFTED", len(fs)))
        return 0 if ok else 1
    rec = {
        "id": "sha256:%s:keystone" % digest(fs),
        "kind": "keystone",
        "subject": "packing-arena",
        "producer": "theorums this_keystone.py 1",
        "at": "2026-12-23T00:00:00Z",
        "payload": {"sha256": digest(fs), "location": "private/keystone",
                    "mediaType": "text/markdown"},
        "meta": {"encrypted": False, "files": fs},
    }
    os.makedirs(os.path.dirname(RECORD), exist_ok=True)
    with open(RECORD, "w") as f:
        json.dump(rec, f, indent=1)
        f.write("\n")
    print("wrote %s (%d file(s), %s)" % (os.path.relpath(RECORD, ROOT), len(fs), digest(fs)[:12]))
    return 0


if __name__ == "__main__":
    sys.exit(main("--verify" in sys.argv))
