"""Validate a lane design note. Offline: no network, no code execution.

A design receipt is a JSON object with a claim, at least one invariant, at least
one refutation, and a prototype object naming the form and an example. It is a
design note, not a proposal: no lane is submitted and no default can change.
"""

from __future__ import annotations

import json
import os
from pathlib import Path

SCHEMA = "mycelium-lane-design@1"


def validate(folder, manifest):
    path = Path(folder) / "receipts" / "design.json"
    if not path.is_file():
        print("     missing receipts/design.json")
        return 1
    data = json.loads(path.read_text(encoding="utf-8"))
    errors = []
    if data.get("schema") != SCHEMA:
        errors.append(f"schema is {data.get('schema')!r}, expected {SCHEMA!r}")
    if not data.get("claim"):
        errors.append("claim is empty")
    for key in ("invariants", "refutations"):
        value = data.get(key)
        if not isinstance(value, list) or not value or not all(isinstance(item, str) and item for item in value):
            errors.append(f"{key} must be a non-empty list of strings")
    prototype = data.get("prototype")
    if not isinstance(prototype, dict) or not prototype.get("format") or not isinstance(prototype.get("example"), dict):
        errors.append("prototype must name a format and carry an example object")
    receipt = {
        "schema": "mycelium-lane-design-check@1",
        "thread": manifest["id"],
        "status": "reproduced" if not errors else "failed",
        "invariants": len(data.get("invariants") or []),
        "refutations": len(data.get("refutations") or []),
        "errors": errors,
    }
    target = os.environ.get("THEORUMS_RECEIPT")
    if target:
        Path(target).parent.mkdir(parents=True, exist_ok=True)
        Path(target).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("     design: %d invariants, %d refutations" % (receipt["invariants"], receipt["refutations"]))
    for error in errors:
        print("     " + error)
    return 0 if not errors else 1


def run(folder, manifest, **kwargs):
    return validate(folder, manifest)
