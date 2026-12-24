"""Validate an agent-path findings receipt. Offline: no network, no code execution.

A findings receipt is a JSON object with a non-empty ``findings`` list; each finding names an
``id``, the ``edge`` an agent hit, and the ``fix`` that would remove it. The adapter fails when
the receipt is missing or a finding is incomplete.
"""

from __future__ import annotations

import json
import os
from pathlib import Path

REQUIRED = ("id", "edge", "fix")


def validate(folder, manifest):
    path = Path(folder) / "receipts" / "agent_path.json"
    if not path.is_file():
        print("     missing receipts/agent_path.json")
        return 1
    data = json.loads(path.read_text(encoding="utf-8"))
    findings = data.get("findings") or []
    incomplete = [
        finding.get("id", "?")
        for finding in findings
        if not all(finding.get(key) for key in REQUIRED)
    ]
    ok = bool(findings) and not incomplete
    receipt = {
        "schema": "mycelium-agent-path-check@1",
        "thread": manifest["id"],
        "status": "reproduced" if ok else "failed",
        "findings": len(findings),
        "incomplete": incomplete,
    }
    target = os.environ.get("THEORUMS_RECEIPT")
    if target:
        Path(target).parent.mkdir(parents=True, exist_ok=True)
        Path(target).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("     agent path: %d findings" % len(findings))
    return 0 if ok else 1


def run(folder, manifest, **kwargs):
    return validate(folder, manifest)
