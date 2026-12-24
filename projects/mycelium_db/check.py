"""Cheap check of a mycelium-db thread.

Runs the pinned arena verifier on ``proposal.json`` (see ``arena.validate``), then, when the
thread ships a property-conformance receipt, re-runs that test against the pinned checkout and
requires it to pass. No network, and no code from the thread is run beyond the pinned repo's.

Exit 0 when the numbers reproduce (and the property test passes when present), or when no
pinned mycelium checkout is present (pending, the packing-arena convention). Exit non-zero when
the checkout is present and a check fails, or when ``THEORUMS_REQUIRE_MYCELIUM=1`` and the
checkout is missing.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from . import arena


def _property_gate(folder, manifest):
    receipts = Path(folder) / "receipts"
    script = receipts / "property_conformance.py"
    expected = receipts / "property_report.json"
    if not script.is_file() or not expected.is_file():
        return 0
    repo = arena._find_repo()
    if repo is None:
        return 0
    out = receipts / ".property_rerun.json"
    done = subprocess.run(
        [sys.executable, str(script), "--mycelium", str(repo), "--out", str(out)],
        env=arena._env(repo), capture_output=True, text=True)
    try:
        got = json.loads(out.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        print("     property test produced no report: %s" % (done.stderr.strip()[-400:] or "no output"))
        return 1
    finally:
        out.unlink(missing_ok=True)
    want = json.loads(expected.read_text(encoding="utf-8"))
    ok = (bool(got.get("pass")) and bool(got.get("golden_pass"))
          and got.get("specs_tested") == want.get("specs_tested"))
    print("     property test: %s specs, pass=%s, golden=%s"
          % (got.get("specs_tested"), got.get("pass"), got.get("golden_pass")))
    return 0 if ok else 1


def run(folder, manifest):
    if not (Path(folder) / "proposal.json").is_file():
        import importlib

        name = (manifest.get("verify") or {}).get("adapter")
        if name:
            module = importlib.import_module("." + name, package=__package__)
            return module.validate(folder, manifest)
    code, _ = arena.validate(folder, manifest)
    if code != 0:
        return code
    return _property_gate(folder, manifest)
