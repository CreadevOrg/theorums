"""The deposit path of a thread, as a dry run: what would be sent, or why nothing can be.

A thread earns a deposit only where the arena's record leaves room for one. Two flags close the
door, and both are this repository's rule (the site itself would publish a proof into either):

  * `best.fills`: the pieces fill the container, so the areas already prove the value; no proof
    is needed, and the arena refuses one;
  * `best.trivial`: an obvious construction, for which nobody is credited; a proof of the value
    earns nothing.

`record_refusals` is that rule in one place: the project's gate calls it before it looks at a
certificate, and this driver runs the gate. Everything else a deposit needs — that the
certificate is about `Proof.lean` as it stands, that the arena's own `check_contribution` and
`merge_contribution` accept the payload — belongs to the project adapter, here
`projects/packing_arena/deposit.py`. This module is the loop, the transcript and the payload.

    python3 -m tools.deposit <thread> [<thread> ...]   # the record, the gate, the verdict
    python3 -m tools.deposit --judged                  # every thread that carries a judge receipt
    python3 -m tools.deposit <thread> --write DIR      # keep the payload it produces, as JSON
    python3 -m tools.deposit <thread> --record FILE    # a local record, to test the ready path

Nothing here sends anything, and exit status is 1 if any thread is refused.
`python3 -m tools.theorums submit <thread> --send` is the send, and it needs the account key.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def record_refusals(record):
    """The refusals a record dictates, in this repository's words.

    The project gate calls this before it looks at a certificate, so a thread is refused for the
    same reason, in the same words, wherever it is read.
    """
    best = record.get("best") or {}
    reasons = []
    if best.get("fills"):
        reasons.append("best.fills: the pieces fill the container, so the areas already prove the"
                       " value; no proof is needed and none is credited")
    if best.get("trivial"):
        reasons.append("best.trivial: an obvious construction, and nobody is credited for it;"
                       " a proof of the value earns nothing")
    return reasons


def judged(folder, manifest):
    """Whether the thread carries the judge receipt its manifest names."""
    receipt = (manifest.get("verify") or {}).get("receipt")
    return bool(receipt) and (folder / receipt).is_file()


def gate(manifest):
    """The module that builds a deposit: the submit adapter if it inspects, else the project's."""
    from tools.theorums import adapter

    module = adapter(manifest["project"], manifest["submit"]["adapter"])
    return module if hasattr(module, "inspect") else adapter(manifest["project"], "deposit")


def plan(folder, manifest, source=None):
    """(payload, lines, refusals): the project's gate, which asks `record_refusals` first."""
    submit = manifest.get("submit") or {}
    if not submit.get("adapter"):
        return None, [], ["submit.status = %r and no submit adapter: nothing to deposit"
                          % submit.get("status")]
    return gate(manifest).inspect(folder, manifest, source=source)


def chosen(argv_ids, every_judged):
    """((folder, manifest), unknown): the threads named, plus every judged one; and the ids that
    name no thread."""
    from tools.theorums import threads

    asked, found = set(argv_ids), []
    for folder, manifest in threads():
        named = manifest["id"] in asked or folder.name in asked
        if named or (every_judged and judged(folder, manifest)):
            found.append((folder, manifest))
            asked.discard(manifest["id"])
            asked.discard(folder.name)
    return found, sorted(asked)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="tools.deposit", description=__doc__.splitlines()[0])
    parser.add_argument("ids", nargs="*", help="thread ids (the folder names under threads/<project>/)")
    parser.add_argument("--judged", action="store_true", help="every thread that carries a judge receipt")
    parser.add_argument("--record", metavar="FILE", help="read this record instead of the live one")
    parser.add_argument("--write", metavar="DIR", help="write each payload to DIR/<thread>.contribution.json")
    parser.add_argument("--json", action="store_true", help="print the payload as JSON")
    args = parser.parse_args(argv)

    if not args.ids and not args.judged:
        raise SystemExit("give thread ids, or --judged (a dry run over all 60 threads is not a plan)")
    found, unknown = chosen(args.ids, args.judged)
    if unknown:
        raise SystemExit("no such thread: %s" % ", ".join(unknown))
    if not found:
        raise SystemExit("no thread with a judge receipt")

    status, verdicts = 0, []
    for folder, manifest in found:
        thread = folder.name
        print("== %s" % thread)
        payload, lines, refusals = plan(folder, manifest, args.record)
        for line in lines:
            print(line)
        for reason in refusals:
            print("REFUSED  " + reason)
        if payload is None:
            status = 1
            verdicts.append((thread, "refused", refusals[0].split(":")[0] if refusals else "no payload"))
            continue
        verdicts.append((thread, "payload", "%s %s/%d" % (payload.get("kind"),
                                                          (payload.get("case") or {}).get("container"),
                                                          (payload.get("case") or {}).get("n", 0))))
        if args.json:
            print(json.dumps(payload, indent=1))
        if args.write:
            out = Path(args.write)
            out.mkdir(parents=True, exist_ok=True)
            path = out / (thread + ".contribution.json")
            path.write_text(json.dumps(payload, indent=1) + "\n")
            print("WROTE    %s" % path)
        if not args.json and not args.write:
            print("PAYLOAD  %s, %d keys (--json to print it, --write DIR to keep it)"
                  % (manifest["submit"]["payload"], len(payload)))

    print("\n%-28s %-8s %s" % ("thread", "verdict", "why"))
    for thread, verdict, why in verdicts:
        print("%-28s %-8s %s" % (thread, verdict, why))
    print("%d thread(s), %d refused, %d with a payload"
          % (len(verdicts), sum(1 for v in verdicts if v[1] == "refused"),
             sum(1 for v in verdicts if v[1] == "payload")))
    return status


if __name__ == "__main__":
    sys.exit(main())
