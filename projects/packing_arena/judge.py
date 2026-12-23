"""The heavy check: the project's own judge, lake comparator --paranoid, in a sandbox.

Needs a built copy of the checker (Lean toolchain and Mathlib). The verdict is written to
the receipt named in the manifest."""

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
KINDS = {"arrangement": "arrangement", "optimality": "optimal", "lower_bound": "lower_bound"}


def checker():
    return Path(os.environ.get("PACKING_ARENA_CHECKER") or ROOT / "vendor" / "packing-arena-verify")


def run(folder, manifest, no_sandbox=False):
    where = checker()
    tool = where / "tools" / "judge_lean.py"
    if not tool.is_file():
        raise SystemExit("no checker at %s: run projects/packing_arena/fetch_checker.py" % where)
    claim = manifest["claim"]
    case = claim["case"]
    family = claim.get("family")
    if not family:
        raise SystemExit("%s: claim.family is required to run the judge" % folder.name)
    kind = KINDS[claim["kind"]]
    status = 0
    for proof in manifest["verify"]["proofs"]:
        command = [sys.executable, str(tool), family, str(case["n"]), kind, str(folder / proof),
                   "--mathlib", str(where / "lean")]
        if claim["kind"] in ("lower_bound", "arrangement") and claim.get("value"):
            command += ["--value", claim["value"]]
        if no_sandbox:
            command.append("--no-sandbox")
        done = subprocess.run(command, capture_output=True, text=True, cwd=where)
        line = (done.stdout.strip().splitlines() or ["{}"])[-1]
        try:
            verdict = json.loads(line)
        except ValueError:
            print(done.stdout[-2000:] + done.stderr[-2000:])
            return 2
        print(json.dumps(verdict))
        receipt = folder / manifest["verify"].get("receipt", "receipts/judge.json")
        previous = {}
        if receipt.is_file():
            previous = json.loads(receipt.read_text())
        previous[proof] = verdict
        receipt.parent.mkdir(parents=True, exist_ok=True)
        receipt.write_text(json.dumps(previous, indent=1) + "\n")
        if not verdict.get("accepted"):
            status = 1
    return status
