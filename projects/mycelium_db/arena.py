"""The mycelium lane arena adapter: check a codec proposal against its pinned harness.

A thread's ``proposal.json`` is a data-only ``mycelium-lane-submission@1`` object and
``report.json`` is the unedited ``python -m experiments.lane_sweep`` report for the same
corpus. This adapter does two independent things in a pinned ``dhaupin/mycelium`` checkout:

1. runs the repository's own validator, ``experiments.lane_submit``, on the two files;
2. re-runs the proposal's spec on the corpus the report describes and compares the
   deterministic metrics (``experiments.lane_sweep.run_spec``), via ``reproduce.py``.

It executes no code from the thread: the proposal is data, and the only code it runs is the
pinned repository's. No network. Nothing is ever submitted; ``submit`` is a dry run.

The checkout is found through ``MYCELIUM_REPO`` or a few sibling paths and must be at the
commit named in ``verify.pins.commit``. When no checkout is present the check is *pending*,
not failed (the same convention as the packing-arena checker); set ``THEORUMS_REQUIRE_MYCELIUM=1``
to make an absent checkout fatal.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent


def _candidates():
    env = os.environ.get("MYCELIUM_REPO")
    if env:
        yield Path(env)
    yield ROOT.parent / "mycelium"
    yield Path("/workspace/mycelium")
    yield ROOT.parent.parent / "mycelium"


def _find_repo():
    for path in _candidates():
        if (path / ".git").exists() and (path / "experiments" / "lane_submit.py").is_file():
            return path.resolve()
    return None


def _head(repo):
    done = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          capture_output=True, text=True)
    return done.stdout.strip() if done.returncode == 0 else ""


def _env(repo):
    env = dict(os.environ)
    env["PYTHONPATH"] = str(repo) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return env


def _pin(manifest):
    return str(manifest.get("verify", {}).get("pins", {}).get("commit", ""))


def _sha_matches(head, pin):
    if len(pin) < 7 or not head:
        return False
    return head == pin or head.startswith(pin) or pin.startswith(head)


def _rel(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def validate(folder, manifest):
    """Return (status_code, receipt). status_code is 0 on success or pending."""
    folder = Path(folder)
    payload = folder / manifest["submit"]["payload"]
    report = folder / "report.json"
    scores = folder / "receipts" / "lane_scores.jsonl"
    receipt = {
        "schema": "mycelium-lane-arena-check@1",
        "thread": manifest["id"],
        "payload": _rel(payload),
        "report": _rel(report),
    }
    for path in (payload, report):
        if not path.is_file():
            receipt.update(status="failed", errors=["missing %s" % path.name])
            print("     missing %s" % path)
            return 1, receipt

    repo = _find_repo()
    if repo is None:
        message = ("no pinned mycelium checkout (set MYCELIUM_REPO to a dhaupin/mycelium "
                   "checkout at %s)" % _pin(manifest))
        receipt.update(status="pending", reason=message)
        print("     " + message)
        return (1 if os.environ.get("THEORUMS_REQUIRE_MYCELIUM") == "1" else 0), receipt

    head = _head(repo)
    receipt.update(repo=str(repo), head=head, pin=_pin(manifest))
    if not _sha_matches(head, _pin(manifest)):
        receipt.update(status="failed", errors=["checkout HEAD %s is not the pinned %s"
                                                % (head or "?", _pin(manifest) or "?")])
        print("     checkout HEAD %s is not the pinned commit %s" % (head or "?", _pin(manifest)))
        return 1, receipt

    # 1. the repository's own validator
    command = [sys.executable, "-m", "experiments.lane_submit",
               "--result", str(payload), "--report", str(report)]
    if scores.is_file():
        command += ["--scores", str(scores)]
    done = subprocess.run(command, cwd=repo, env=_env(repo), capture_output=True, text=True)
    try:
        verdict = json.loads(done.stdout)
    except ValueError:
        verdict = {"valid": False, "status": "unreadable",
                   "errors": [(done.stdout + done.stderr).strip()[-800:]]}
    receipt["validator"] = {k: verdict.get(k) for k in ("valid", "status", "lane_id", "errors")}
    if done.returncode != 0 or not verdict.get("valid"):
        receipt.update(status="failed")
        print("     lane_submit rejected the payload: %s" % (verdict.get("errors") or done.stderr.strip()))
        return 1, receipt

    # 2. independent recomputation on the pinned harness
    rtol = os.environ.get("MYCELIUM_MSE_RTOL", "1e-3")
    done = subprocess.run(
        [sys.executable, str(HERE / "reproduce.py"),
         "--proposal", str(payload), "--report", str(report), "--mse-rtol", rtol],
        cwd=repo, env=_env(repo), capture_output=True, text=True)
    try:
        reproduced = json.loads(done.stdout)
    except ValueError:
        reproduced = {"reproduced": False, "errors": [(done.stdout + done.stderr).strip()[-800:]]}
    receipt["reproduction"] = reproduced
    if done.returncode != 0 or not reproduced.get("reproduced"):
        receipt.update(status="failed")
        print("     numbers did not reproduce: %s" % (reproduced.get("errors") or done.stderr.strip()))
        return 1, receipt

    receipt["status"] = "reproduced"
    target = os.environ.get("THEORUMS_RECEIPT")
    if target:
        Path(target).parent.mkdir(parents=True, exist_ok=True)
        Path(target).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("     %s: validator %s, reproduced %s B / MSE %s"
          % (verdict.get("lane_id"), verdict.get("status"),
             reproduced["measured"]["bytes_per_code"], reproduced["measured"]["mse"]))
    return 0, receipt


def run(folder, manifest, **kwargs):
    """Verify (default) or submit (dry run only) one codec-proposal thread."""
    code, receipt = validate(folder, manifest)
    if "dry_run" in kwargs:
        if not kwargs["dry_run"]:
            raise SystemExit("submitting a mycelium lane is not authorized; this adapter is dry-run only")
        payload = folder / manifest["submit"]["payload"]
        print("dry run: would submit %s to %s; not sent"
              % (payload.name, manifest["submit"].get("credential_env")))
        return 0 if code == 0 else code
    return code
