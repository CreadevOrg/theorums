"""Discovery threads for the theorums monorepo.

A thread is a folder `threads/<project>/<id>/` with a `thread.toml` manifest, its
artefacts (a Lean proof, a contribution payload, a proposal) and its receipts. The manifest
says how the thread is checked and how it would be submitted; this tool reads those
declarations and runs them.

    python3 -m tools.theorums lint                      # manifests, files, secrets, payloads
    python3 -m tools.theorums check [ID...]             # cheap project checks, no Lean
    python3 -m tools.theorums verify ID                 # heavy check (Lean comparator)
    python3 -m tools.theorums submit ID [--dry-run|--send]
    python3 -m tools.theorums publish ID --repo DIR     # copy a thread to a public repo
    python3 -m tools.theorums status
"""

from __future__ import annotations

import argparse
import importlib
import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
THREADS = ROOT / "threads"

PROJECTS = {"packing-arena", "mycelium-db"}
KINDS = {"lean-proof", "packing", "codec-proposal", "theorem"}
STATUSES = {"draft", "running", "verified", "submitted", "accepted", "declined", "abandoned"}
SUBMIT_STATUSES = {"none", "not-submitted", "dry-run", "sent", "accepted", "rejected"}

SECRETS = (
    (re.compile(r"\bpa_[A-Za-z0-9]{16,}"), "a Packing Arena account key"),
    (re.compile(r"\bghp_[A-Za-z0-9]{20,}"), "a GitHub token"),
    (re.compile(r"\bgithub_pat_[A-Za-z0-9_]{20,}"), "a GitHub token"),
    (re.compile(r"\bsb_secret_[A-Za-z0-9_-]{10,}"), "a Supabase secret key"),
    (re.compile(r"BEGIN [A-Z ]*PRIVATE KEY"), "a private key"),
    (re.compile(r"\bxox[baprs]-[A-Za-z0-9-]{10,}"), "a Slack token"),
)


def threads():
    """Every thread, as (folder, manifest), in path order."""
    for path in sorted(THREADS.glob("*/*/thread.toml")):
        with open(path, "rb") as f:
            yield path.parent, tomllib.load(f)


def adapter(project, name):
    """The module of an adapter: projects/<project>/<name>.py, hyphens to underscores."""
    module = "projects." + project.replace("-", "_") + "." + name
    try:
        return importlib.import_module(module)
    except ModuleNotFoundError as error:
        raise SystemExit("no adapter %s (%s)" % (module, error))


def text_files(folder):
    for path in sorted(folder.rglob("*")):
        if path.is_file() and path.suffix in {".toml", ".json", ".lean", ".md", ".py", ".yml", ".yaml", ".txt"}:
            yield path


def lint_one(folder, manifest):
    """Everything that can be decided without running the check."""
    errors = []
    where = str(folder.relative_to(ROOT))

    required = ("id", "project", "kind", "title", "owner", "status", "created", "claim", "verify", "submit")
    missing = [key for key in required if key not in manifest]
    if missing:
        return ["%s: missing %s" % (where, ", ".join(missing))]

    if manifest["id"] != folder.name:
        errors.append("%s: id %r is not the folder name" % (where, manifest["id"]))
    if folder.parent.name != manifest["project"]:
        errors.append("%s: project %r is not the parent folder" % (where, manifest["project"]))
    if manifest["project"] not in PROJECTS:
        errors.append("%s: unknown project %r" % (where, manifest["project"]))
    if manifest["kind"] not in KINDS:
        errors.append("%s: unknown kind %r" % (where, manifest["kind"]))
    if manifest["status"] not in STATUSES:
        errors.append("%s: unknown status %r" % (where, manifest["status"]))

    verify = manifest["verify"]
    if "adapter" not in verify:
        errors.append("%s: verify.adapter is required" % where)
    else:
        try:
            adapter(manifest["project"], verify["adapter"])
        except SystemExit as error:
            errors.append("%s: %s" % (where, error))

    submit = manifest["submit"]
    internal = submit.get("status") == "none"
    for key in () if internal else ("adapter", "payload", "credential_env"):
        if key not in submit:
            errors.append("%s: submit.%s is required" % (where, key))
    if submit.get("status") not in SUBMIT_STATUSES:
        errors.append("%s: submit.status %r is not one of %s"
                      % (where, submit.get("status"), sorted(SUBMIT_STATUSES)))
    if submit.get("credential_env", "").startswith("pa_"):
        errors.append("%s: submit.credential_env holds a key, not the name of a variable" % where)
    if submit.get("status") in {"sent", "accepted"} and not submit.get("receipt"):
        errors.append("%s: submit.receipt is required once a submission is sent" % where)

    payload = folder / submit.get("payload", "")
    if internal:
        payload = folder / "absent"
    if submit.get("payload") and not payload.is_file() and not internal:
        errors.append("%s: no payload %s" % (where, submit["payload"]))
    elif payload.is_file():
        try:
            document = json.loads(payload.read_text())
        except ValueError as error:
            errors.append("%s: payload is not JSON: %s" % (where, error))
        else:
            if manifest["project"] == "packing-arena":
                fmt = document.get("format", "")
                if not fmt.startswith("packing-arena-"):
                    errors.append("%s: payload format %r" % (where, fmt))
                if document.get("case") != manifest["claim"].get("case"):
                    errors.append("%s: payload case is not the claim's case" % where)

    proofs = verify.get("proofs", [])
    if manifest["kind"] == "lean-proof":
        pins = verify.get("pins", {})
        for key in ("repo", "commit", "toolchain"):
            if not pins.get(key):
                errors.append("%s: verify.pins.%s is required for a Lean proof" % (where, key))
        if not proofs:
            errors.append("%s: verify.proofs is required for a Lean proof" % where)
        if not internal and not submit.get("public_repo"):
            errors.append("%s: submit.public_repo is required: the certificate needs a public repo" % where)
    for proof in proofs:
        if not (folder / proof).is_file():
            errors.append("%s: no proof %s" % (where, proof))

    for path in text_files(folder):
        body = path.read_text(errors="replace")
        for pattern, what in SECRETS:
            if pattern.search(body):
                errors.append("%s: %s looks like %s" % (path.relative_to(ROOT), what, what))
    return errors


def cmd_lint(_args):
    bad = 0
    count = 0
    for folder, manifest in threads():
        count += 1
        errors = lint_one(folder, manifest)
        if errors:
            bad += 1
            for error in errors:
                print("FAIL " + error)
        else:
            print("ok   %s" % folder.relative_to(ROOT))
    print("%d thread(s), %d invalid" % (count, bad))
    return 1 if bad else 0


def selected(ids):
    for folder, manifest in threads():
        if not ids or manifest["id"] in ids:
            yield folder, manifest


def cmd_check(args):
    status = 0
    for folder, manifest in selected(args.ids):
        module = adapter(manifest["project"], "check")
        code = module.run(folder, manifest)
        print("%-4s %s" % ("ok" if code == 0 else "FAIL", folder.relative_to(ROOT)))
        status |= code
    return status


def cmd_verify(args):
    for folder, manifest in selected([args.id]):
        module = adapter(manifest["project"], manifest["verify"]["adapter"])
        return module.run(folder, manifest, no_sandbox=args.no_sandbox)
    raise SystemExit("no thread %s" % args.id)


def cmd_submit(args):
    folder, manifest = next(selected([args.id]))
    submit = manifest["submit"]
    if submit.get("status") == "none":
        print("     internal thread: nothing to deposit")
        return 0
    module = adapter(manifest["project"], submit["adapter"])
    dry_run = not args.send
    return module.run(folder, manifest, dry_run=dry_run)


def cmd_publish(args):
    folder, manifest = next(selected([args.id]))
    target = Path(args.repo).resolve()
    if not (target / ".git").is_dir():
        raise SystemExit("%s is not a git repository" % target)
    kind = manifest["project"]
    module = adapter(kind, "publish")
    return module.run(folder, manifest, target)


def cmd_status(_args):
    print("%-28s %-14s %-11s %-10s %s" % ("id", "project", "kind", "status", "submission"))
    for folder, manifest in threads():
        print("%-28s %-14s %-11s %-10s %s" % (
            manifest["id"], manifest["project"], manifest["kind"],
            manifest["status"], manifest["submit"].get("status", "?")))
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(prog="theorums", description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("lint", help="check every manifest, file and payload").set_defaults(func=cmd_lint)

    check = sub.add_parser("check", help="cheap project checks that need no Lean")
    check.add_argument("ids", nargs="*")
    check.set_defaults(func=cmd_check)

    verify = sub.add_parser("verify", help="run the heavy check of one thread")
    verify.add_argument("id")
    verify.add_argument("--no-sandbox", action="store_true", help="for a proof written here")
    verify.set_defaults(func=cmd_verify)

    submit = sub.add_parser("submit", help="send the payload of one thread")
    submit.add_argument("id")
    submit.add_argument("--send", action="store_true", help="really send it (default: dry run)")
    submit.set_defaults(func=cmd_submit)

    publish = sub.add_parser("publish", help="copy a thread into a public repository")
    publish.add_argument("id")
    publish.add_argument("--repo", required=True, help="a checkout of the public repository")
    publish.set_defaults(func=cmd_publish)

    sub.add_parser("status", help="one line per thread").set_defaults(func=cmd_status)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
