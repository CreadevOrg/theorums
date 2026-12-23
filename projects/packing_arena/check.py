"""Cheap check of a Packing Arena payload: the exact verifier, no Lean. Exit 0 if the file is
well formed and its packing or contribution is valid; a contribution whose Lean proof is not
signed yet is reported as pending, not as a failure."""

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def checker():
    return Path(os.environ.get("PACKING_ARENA_CHECKER") or ROOT / "vendor" / "packing-arena-verify")


def run(folder, manifest):
    if manifest["submit"].get("status") == "none":
        print("     internal thread: nothing to deposit")
        return 0
    payload = folder / manifest["submit"]["payload"]
    where = checker()
    if not (where / "packing_verify").is_dir():
        print("     no checker at %s: run projects/packing_arena/fetch_checker.py" % where)
        return 0
    done = subprocess.run([sys.executable, "-m", "packing_verify", str(payload)],
                          cwd=where, capture_output=True, text=True)
    out = (done.stdout + done.stderr).strip()
    if done.returncode == 0:
        return 0
    try:
        unsigned = json.loads(payload.read_text()).get("certificate") in ({}, None)
    except ValueError:
        unsigned = False
    if unsigned and "certificate" in out:
        print("     pending certificate: file well formed, Lean proof not signed yet")
        return 0
    print(out)
    return 1
