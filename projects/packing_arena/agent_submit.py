"""Send the contribution of a thread to Packing Arena with the account key of its user.

The gate of `deposit.py` runs first and refuses a thread whose record needs no proof
(`best.fills`), credits none (`best.trivial`), already carries a Lean proof, is not verified,
or whose certificate is not about `Proof.lean` as it stands. Only what the gate accepts is
sent, and the payload that goes out is the committed contribution file.

Dry run by default; `--send` needs the environment variable named in the manifest. The answer
(an id) is written to the receipt named in the manifest, and `submit.status` becomes `sent`.
"""

import json
import os
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path

from . import deposit

RPC = "https://xmdxifmetlunjegcxihx.supabase.co/rest/v1/rpc/agent_submit"
PUBLIC_KEY = "sb_publishable_whoZkiuXs32Dq7GXPBZPug_fN4sjwiv"


def run(folder, manifest, dry_run=True):
    payload, lines, refusals = deposit.inspect(folder, manifest)
    for line in lines:
        print(line)
    if refusals:
        for reason in refusals:
            print("REFUSED  " + reason)
        return 1
    payload_path = folder / manifest["submit"]["payload"]
    if dry_run:
        print("DRY RUN  would send %s to %s" % (manifest["submit"]["payload"], RPC))
        return 0
    name = manifest["submit"]["credential_env"]
    key = os.environ.get(name, "")
    key_file = os.environ.get(name + "_FILE")
    if not key and key_file:
        key = Path(key_file).read_text().strip()
    if not key.startswith("pa_"):
        sys.stdout.flush()
        raise SystemExit("set %s, or %s to a file holding it (shown once, on the account page)"
                         % (name, name + "_FILE"))
    body = json.dumps({"key": key, "payload": json.loads(payload_path.read_text())}).encode()
    request = urllib.request.Request(RPC, body, {"Content-Type": "application/json", "apikey": PUBLIC_KEY})
    try:
        with urllib.request.urlopen(request, timeout=60) as answer:
            result = json.load(answer)
    except urllib.error.HTTPError as error:
        sys.stdout.flush()
        raise SystemExit(error.read().decode()[:2000]) from None
    print(json.dumps(result))
    receipt_name = manifest["submit"].get("receipt", "receipts/submission.json")
    receipt = folder / receipt_name
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(result, indent=1) + "\n")
    if result.get("id"):
        _mark_sent(folder, receipt_name)
        print("SENT     submission %s (%s)" % (result["id"], result.get("status", "?")))
        return 0
    return 1


def _mark_sent(folder, receipt):
    """submit.status = sent and submit.receipt, in the manifest's own [submit] table."""
    path = folder / "thread.toml"
    head, sep, tail = path.read_text().partition("[submit]")
    if not sep:
        return
    tail, count = re.subn(r'(?m)^status = "[^"]*"', 'status = "sent"', tail, count=1)
    if not count:
        return
    if not re.search(r"(?m)^receipt = ", tail):
        tail = re.sub(r"(?m)^(status = \"sent\")$", r'\1\nreceipt = "%s"' % receipt, tail, count=1)
    path.write_text(head + sep + tail)
