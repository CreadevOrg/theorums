"""The mycelium lane arena adapter: verify a data-only codec proposal in a pinned checkout.

A thread's ``proposal.json`` is a data-only ``mycelium-lane-submission@1`` object. This
adapter runs the pinned repository's own verifier, ``mycelium.lane_lab.verify_submission``,
inside a checkout of ``dhaupin/mycelium`` at the commit named in ``verify.pins.commit``.
The verifier rebuilds the registered corpus profile from its local generator, rebuilds the
LaneSpec from JSON, re-runs it, and compares bytes, MSE, self-hit, and (for held-out
profiles) recall. It never executes the submission's ``command`` or any thread code.

When a ``report.json`` is present the adapter also checks that its ``corpus.hash`` matches
the proposal's ``corpus_hash``. No network. Nothing is ever submitted; ``submit`` is a dry
run.

The checkout is found through ``MYCELIUM_REPO`` or a few sibling paths and must be at the
pinned commit. When no checkout is present the check is *pending*, not failed; set
``THEORUMS_REQUIRE_MYCELIUM=1`` to make an absent checkout fatal.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

VERIFY_SNIPPET = """
import json, sys
from mycelium.lane_lab import verify_submission
data = json.loads(open(sys.argv[1], encoding="utf-8").read())
receipt = verify_submission(data)
keep = ("schema", "valid", "status", "lane_id", "spec_hash", "corpus_hash",
        "corpus_profile", "checks", "errors")
print(json.dumps({k: receipt.get(k) for k in keep}))
"""


TIMING_FIELDS = {"fit_ms", "encode_ms", "decode_ms", "search_ms"}


def _strip_timing(node) -> None:
    """A receipt is a reproduction artifact; milliseconds would make it differ each run."""
    if isinstance(node, dict):
        for key in list(node):
            if key in TIMING_FIELDS:
                del node[key]
            else:
                _strip_timing(node[key])
    elif isinstance(node, list):
        for item in node:
            _strip_timing(item)


def _candidates():
    env = os.environ.get("MYCELIUM_REPO")
    if env:
        yield Path(env)
    yield ROOT.parent / "mycelium"
    yield Path("/workspace/mycelium")
    yield ROOT.parent.parent / "mycelium"


def _find_repo():
    for path in _candidates():
        if (path / ".git").exists() and (path / "mycelium" / "lane_lab.py").is_file():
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
    receipt = {
        "schema": "mycelium-lane-arena-check@1",
        "thread": manifest["id"],
        "payload": _rel(payload),
    }
    if not payload.is_file():
        receipt.update(status="failed", errors=["missing %s" % payload.name])
        print("     missing %s" % payload.name)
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

    # 1. the repository's own data-only verifier
    done = subprocess.run(
        [sys.executable, "-c", VERIFY_SNIPPET, str(payload)],
        cwd=repo, env=_env(repo), capture_output=True, text=True)
    try:
        verdict = json.loads(done.stdout)
    except ValueError:
        verdict = {"valid": False, "status": "unreadable",
                   "errors": [(done.stdout + done.stderr).strip()[-800:]]}
    receipt["validator"] = {k: verdict.get(k) for k in
                            ("valid", "status", "lane_id", "spec_hash", "corpus_hash",
                             "corpus_profile", "checks", "errors")}
    _strip_timing(receipt["validator"])
    if done.returncode != 0 or not verdict.get("valid") or verdict.get("status") != "reproduced":
        receipt.update(status="failed")
        print("     lane verify rejected or did not reproduce: %s"
              % (verdict.get("errors") or verdict.get("checks", {}).get("mismatched_metrics")
                 or done.stderr.strip()))
        return 1, receipt

    # 2. optional cross-check that report.json describes the same corpus
    if report.is_file():
        try:
            reported = json.loads(report.read_text(encoding="utf-8"))
        except ValueError:
            reported = {}
        report_hash = (reported.get("corpus") or {}).get("hash")
        if report_hash and report_hash != verdict.get("corpus_hash"):
            receipt.update(status="failed",
                           errors=["report.json corpus %s does not match proposal %s"
                                   % (report_hash, verdict.get("corpus_hash"))])
            print("     report.json corpus does not match the proposal")
            return 1, receipt
        receipt["report"] = _rel(report)
        receipt["report_corpus"] = report_hash

    receipt["status"] = "reproduced"
    target = os.environ.get("THEORUMS_RECEIPT")
    if target:
        Path(target).parent.mkdir(parents=True, exist_ok=True)
        Path(target).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    measured = (verdict.get("checks") or {}).get("measured_metrics") or {}
    print("     %s: verified on %s, reproduced %s B / MSE %s"
          % (verdict.get("lane_id"), verdict.get("corpus_profile"),
             measured.get("bytes_per_code"), measured.get("mse")))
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
