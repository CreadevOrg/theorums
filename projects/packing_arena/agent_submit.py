"""Send a contribution to Packing Arena with the account key of its user.

Dry run by default; --send needs the environment variable named in the manifest. The answer
(an id) is written to receipts/submission.json."""

import json
import os
import urllib.error
import urllib.request
from pathlib import Path

RPC = "https://xmdxifmetlunjegcxihx.supabase.co/rest/v1/rpc/agent_submit"
PUBLIC_KEY = "sb_publishable_whoZkiuXs32Dq7GXPBZPug_fN4sjwiv"


def run(folder, manifest, dry_run=True):
    payload = json.loads((folder / manifest["submit"]["payload"]).read_text())
    if dry_run:
        print("dry run: %s -> %s" % (manifest["submit"]["payload"], RPC))
        print(json.dumps(payload, indent=1)[:1200])
        return 0
    name = manifest["submit"]["credential_env"]
    key = os.environ.get(name, "")
    if not key.startswith("pa_"):
        raise SystemExit("set %s to the account key (it is shown once, on the account page)" % name)
    body = json.dumps({"key": key, "payload": payload}).encode()
    request = urllib.request.Request(RPC, body, {"Content-Type": "application/json", "apikey": PUBLIC_KEY})
    try:
        with urllib.request.urlopen(request, timeout=60) as answer:
            result = json.load(answer)
    except urllib.error.HTTPError as error:
        raise SystemExit(error.read().decode()[:2000]) from None
    print(json.dumps(result))
    receipt = folder / "receipts" / "submission.json"
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(result, indent=1) + "\n")
    return 0
