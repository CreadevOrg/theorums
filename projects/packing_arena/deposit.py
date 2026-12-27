"""The gate between a verified thread and a deposit at Packing Arena.

Two things are the arena's to decide, and its own code decides them here: whether the
contribution is well formed and possible against the record
(`packing_verify.deposits.check_contribution`), and what the deposit would change
(`tools/add_deposit.merge_contribution`, the function the site publishes with). What this
adapter adds is the rest of "what the arena expects":

  * the thread is verified, with a judge verdict (the receipt, or the certificate's own);
  * the certificate is about this very thread: the same case, kind and value as the record,
    the same public repository, the same `Proof.lean` path, sha256 and byte count, and the
    pinned toolchain and the current statement hash (a changed statement is a proof that has
    to be certified again);
  * the payload is the certificate's own, not a manifest's memory of it;
  * nothing is sent where nothing can come of it: `best.fills` (the areas already prove the
    value), `best.trivial` (nobody is credited for an obvious construction), a Lean proof
    already on file, or a thread that was already sent.

The refusals are the point of the gate. A refusal names the record or the file, so that the
answer is checkable without reading this module.

    python3 -m tools.theorums submit <thread>            # this gate, as a dry run
    python3 -m tools.theorums submit <thread> --send     # the same gate, then the arena
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path

from tools.deposit import record_refusals

ROOT = Path(__file__).resolve().parents[2]
RAW = "https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/main/data/records/%s/%d.json"
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
KINDS = {"optimal": "optimal", "optimality": "optimal", "lower_bound": "lower_bound"}
CONTRIBUTION_FORMAT = "packing-arena-contribution-1"


class Refused(Exception):
    """The thread cannot be deposited, for the reasons given."""

    def __init__(self, *reasons):
        self.reasons = list(reasons)
        Exception.__init__(self, "; ".join(self.reasons))


class Arena:
    """The arena's modules, imported once from a checkout of Packing Arena Verify."""

    def __init__(self):
        self.where = checkout()
        from packing_verify import certificates, deposits, lean, records

        self.certificates = certificates
        self.deposits = deposits
        self.lean = lean
        self.records = records
        self.add_deposit = _add_deposit(self.where)


def checkout():
    """The checkout whose rules decide a deposit.

    `vendor/packing-arena-main` is `main`, fetched by `fetch_checker.py --live`: the live
    record and the rules the site publishes with. The pinned `vendor/packing-arena-verify`
    is the judge's checkout, and its rules may be older; it is the fallback only.
    """
    live = Path(os.environ.get("PACKING_ARENA_DEPOSIT") or ROOT / "vendor" / "packing-arena-main")
    pinned = Path(os.environ.get("PACKING_ARENA_CHECKER") or ROOT / "vendor" / "packing-arena-verify")
    for where in (live, pinned):
        if (where / "packing_verify" / "deposits.py").is_file() and (where / "tools" / "add_deposit.py").is_file():
            if str(where) not in sys.path:
                sys.path.insert(0, str(where))
            return where
    raise Refused("no arena checkout: run python3 projects/packing_arena/fetch_checker.py --live"
                  " (looked at %s and %s)" % (live, pinned))


def _add_deposit(where):
    spec = importlib.util.spec_from_file_location("theorums_add_deposit", str(where / "tools" / "add_deposit.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def live_record(family, n, source=None):
    """(record, where) of a case: data/records/<family>/<n>.json of the arena's main.

    The data snapshot of a pinned checker is older than some records, so the record is read
    live unless PACKING_ARENA_DATA names a directory that holds records/ (work offline), or
    `source` names one record file (a test of the ready path, or a pinned copy).
    """
    if source:
        path = Path(source)
        if not path.is_file():
            raise Refused("no record file %s" % path)
        return json.loads(path.read_text()), str(path)
    data = os.environ.get("PACKING_ARENA_DATA")
    if data:
        path = Path(data) / "records" / family / ("%d.json" % n)
        if not path.is_file():
            raise Refused("no record %s (PACKING_ARENA_DATA)" % path)
        return json.loads(path.read_text()), str(path)
    url = RAW % (family, n)
    request = urllib.request.Request(url, headers={"User-Agent": "theorums-deposit"})
    try:
        with urllib.request.urlopen(request, timeout=30) as answer:
            return json.loads(answer.read()), url
    except (OSError, ValueError) as error:
        raise Refused("the live record could not be read from %s: %s (or set PACKING_ARENA_DATA)"
                      % (url, error))


def submission(folder, submit):
    """The receipt of an earlier send, or {}."""
    receipt = submit.get("receipt")
    path = folder / receipt if receipt else None
    if path is not None and path.is_file():
        try:
            return json.loads(path.read_text())
        except ValueError:
            return {}
    return {}


def certificate(folder, manifest, payload):
    """(bundle, where): the certificate of the certify run, or the one in the payload."""
    path = folder / "receipts" / (manifest["id"] + ".certificate.json")
    if path.is_file():
        return json.loads(path.read_text()), str(path.relative_to(folder))
    bundle = payload.get("certificate")
    if not isinstance(bundle, dict) or not bundle:
        raise Refused("no certificate: neither receipts/%s.certificate.json nor a certificate in %s"
                      % (manifest["id"], manifest["submit"]["payload"]))
    return bundle, manifest["submit"]["payload"]


def same_value(arena, a, b):
    try:
        return arena.records.compare_values(a, b) == 0
    except (ValueError, ArithmeticError, KeyError, IndexError, TypeError):
        return False


def payload_of(bundle, claim, previous):
    """The contribution, rebuilt from the certificate: the certified case, kind and value."""
    kind = "optimality" if claim["kind"] == "optimal" else "lower_bound"
    doc = {"format": CONTRIBUTION_FORMAT, "case": claim["case"], "kind": kind, "certificate": bundle}
    doc["value" if kind == "optimality" else "bound"] = claim["value"]
    if "paper" in previous:
        doc["paper"] = previous["paper"]
    return doc


def would_publish(arena, record, payload, claim):
    """("publish"|"refuse"|"undecided", what): what the site's own merge would do with it."""
    record = json.loads(json.dumps(record))
    record.setdefault("credits", {})
    for slot in ("first_lean_proof", "best_proof", "lower_bound"):
        record["credits"].setdefault(slot, None)
    deposit = {"id": 0, "created_at": "1970-01-01T00:00:00Z", "confirmed_names": [],
               "display_name": arena.certificates.author(claim), "payload": payload}
    try:
        _record, what = arena.add_deposit.merge_contribution(record, deposit)
    except arena.add_deposit.Refused as error:
        return "refuse", str(error)
    except (KeyError, TypeError, ValueError, ArithmeticError) as error:
        return "undecided", "%s: %s" % (type(error).__name__, error)
    return "publish", what


def inspect(folder, manifest, record=None, source=None):
    """(payload, lines, refusals): the deposit, what was found, and why it cannot go.

    `record` is the case's record already read; `source` names a record file to read instead of
    the live one. Neither is needed by `theorums submit`, which reads the live record itself.
    """
    lines, refusals = [], []

    def say(fmt, *args):
        lines.append(fmt % args if args else fmt)

    def refuse(*reasons):
        refusals.extend(reasons)

    thread, submit = manifest["id"], manifest["submit"]
    claim_doc = manifest["claim"]
    case = claim_doc.get("case") or {}
    family = claim_doc.get("family")
    kind = KINDS.get(claim_doc.get("kind"))
    value = claim_doc.get("value")
    if not family or not case.get("piece") or not case.get("container") or not isinstance(case.get("n"), int):
        return None, lines, ["claim.family and claim.case {piece, container, n} are required"]
    if kind is None:
        return None, lines, ["claim.kind %r is not optimal, optimality or lower_bound" % claim_doc.get("kind")]
    if not isinstance(value, str) or not value:
        return None, lines, ["claim.value is required"]

    if record is None:
        try:
            record, where = live_record(family, case["n"], source)
        except Refused as error:
            return None, lines, error.reasons
    else:
        where = "the record given"
    best, credits = record.get("best") or {}, record.get("credits") or {}
    proved = best.get("proved") or {}
    flags = [name for name in ("trivial", "fills") if best.get(name)]
    proof_flag = "a Lean proof is on file" if proved.get("lean") else (
        "proved on paper by %s" % proved.get("name") if proved else "no proof on file")
    say("record   %s/%d from %s" % (family, case["n"], where))
    if best:
        say("         best = %s  (%s%s)" % (best.get("value"), proof_flag,
                                           ", " + ", ".join(flags) if flags else ""))
    else:
        say("         no packing on file, only the bound %s"
            % (credits.get("lower_bound") or {}).get("value", "?"))
    if record.get("case") != case:
        refuse("the record is about another case: %s" % (record.get("case"),))
    refuse(*record_refusals(record))

    stop = []
    if manifest["kind"] != "lean-proof":
        stop.append("%s is a %s: only a Lean proof has a certificate to deposit"
                    % (thread, manifest["kind"]))
    if not manifest["verify"].get("proofs"):
        stop.append("verify.proofs is empty: there is no proof to deposit")
    if submit.get("status") == "none":
        stop.append("the thread is internal (submit.status = none): nothing to deposit")
    if stop:
        return None, lines, refusals + stop
    if manifest["status"] != "verified":
        refuse("the thread is %r, not verified" % manifest["status"])
    sent = submission(folder, submit)
    if sent.get("id"):
        refuse("already sent as submission %s (%s): nothing to send"
               % (sent["id"], sent.get("status")))

    try:
        arena = Arena()
    except Refused as error:
        return None, lines, refusals + error.reasons

    if best and kind == "optimal" and best.get("value") and not same_value(arena, value, best["value"]):
        refuse("the thread proves %s, and the record is now %s" % (value, best["value"]))

    try:
        previous = json.loads((folder / submit["payload"]).read_text())
    except (OSError, ValueError) as error:
        return None, lines, refusals + ["no readable payload %s: %s" % (submit["payload"], error)]
    try:
        bundle, cert_where = certificate(folder, manifest, previous)
    except Refused as error:
        return None, lines, refusals + error.reasons
    try:
        claim = arena.certificates.read(bundle)
    except arena.certificates.Invalid as error:
        return None, lines, refusals + ["%s: %s" % (cert_where, error)]
    proof, pin = claim["proof"], manifest["verify"].get("pins") or {}
    say("cert     %s: %s %s/%d %s (signed %s, bundle %.1f kB)"
        % (cert_where, claim["kind"], family, case["n"], claim["value"], claim["date"],
           len(json.dumps(bundle)) / 1024.0))
    say("         proof %s %s %s" % (proof["repository"], proof["commit"][:12], proof["path"]))
    _signature(arena, bundle, say, refuse)

    if claim["case"] != case:
        refuse("the certificate is about %s, the thread claims %s" % (claim["case"], case))
    if claim["kind"] != kind:
        refuse("the certificate is a proof of kind %r, the thread claims %r" % (claim["kind"], kind))
    if claim["value"] != value:
        refuse("the certificate proves %r, the manifest claims %r" % (claim["value"], value))

    entries = arena.lean.families()
    challenge = None
    entry = next((f for f in entries.values()
                  if (f["piece"], f["container"]) == (case["piece"], case["container"])), None)
    if entry is None:
        refuse("the arena has no family for %s in %s" % (case["piece"], case["container"]))
    else:
        if entry["id"] != family:
            refuse("the case is family %r, the manifest claims %r" % (entry["id"], family))
        if kind == "optimal" and best and claim["value"] != best.get("value"):
            refuse("the certificate proves %r, and the record is now %r: it must be certified again"
                   % (claim["value"], best.get("value")))
        try:
            here = arena.certificates.statement_hash(entry, case["n"], claim["kind"], claim["value"])
            challenge = arena.lean.challenge(entry, case["n"], claim["kind"], claim["value"])
        except (ValueError, ArithmeticError) as error:
            refuse("the arena cannot state this case: %s" % error)
        else:
            if here != claim["statement"]:
                refuse("the statement of this case has changed since the certificate was signed:"
                       " the proof must be certified again")

    expected = "threads/packing-arena/%s/%s" % (thread, manifest["verify"]["proofs"][0])
    try:
        data = (folder / manifest["verify"]["proofs"][0]).read_bytes()
    except OSError as error:
        return None, lines, refusals + ["no readable proof %s: %s"
                                        % (manifest["verify"]["proofs"][0], error)]
    digest = hashlib.sha256(data).hexdigest()
    if proof["path"] != expected:
        refuse("the certificate names %s, the thread's proof is %s" % (proof["path"], expected))
    if proof["repository"] != submit.get("public_repo"):
        refuse("the certificate credits %s, not the public repository %s"
               % (proof["repository"], submit.get("public_repo")))
    if proof["sha256"] != digest:
        refuse("Proof.lean is not the file that was certified (certificate %s..., file %s...):"
               " the proof must be certified again" % (proof["sha256"][:12], digest[:12]))
    elif proof["bytes"] != arena.lean.size(data.decode("utf-8")):
        refuse("the certificate says %d bytes without comments, the file is %d"
               % (proof["bytes"], arena.lean.size(data.decode("utf-8"))))
    if claim["lean"] != pin.get("toolchain"):
        refuse("the certificate was judged with %s, the thread pins %s"
               % (claim["lean"], pin.get("toolchain")))
    say("         sha256 %s (the file, %d bytes without comments)" % (digest[:12], proof["bytes"]))
    if challenge is not None:
        _statement_file(folder, challenge, say)

    on_file = proved.get("lean") or (credits.get("first_lean_proof") or {}).get("lean") or {}
    if on_file:
        holder = proved if proved.get("lean") else (credits.get("first_lean_proof") or {})
        if on_file.get("sha256") == proof["sha256"]:
            refuse("this very proof is already in the record, certified on %s: nothing to send"
                   % claim["date"])
        else:
            refuse("a Lean proof is already on file (%s, %d bytes): the credit is taken"
                   % (holder.get("name"), on_file.get("bytes", 0)))

    _judged(folder, manifest, claim, say, refuse)

    doc = payload_of(bundle, claim, previous)
    if previous != doc:
        keys = [k for k in sorted(set(previous) | set(doc)) if previous.get(k) != doc.get(k)]
        refuse("the payload %s is not the certificate's own (%s differ): rewrite it from the certificate"
               % (submit["payload"], ", ".join(keys)))
    else:
        say("payload  %s is the certificate's own case, kind and value" % submit["payload"])

    report = arena.deposits.check_contribution(doc, record, thread)
    if report.ok:
        say("arena    check_contribution: ok%s" % (" (" + "; ".join(report.notes) + ")" if report.notes else ""))
    else:
        refuse(*["the arena's checker: %s" % error for error in report.errors])

    verdict, what = would_publish(arena, record, doc, claim)
    if verdict == "publish":
        say("arena    merge_contribution: would publish %r" % what)
    else:
        refuse("the arena would %s: %s" % (verdict, what))

    if refusals:
        return None, lines, refusals
    return doc, lines, []


def _signature(arena, bundle, say, refuse):
    """The Sigstore signature, when the library is there: the site checks it before publishing."""
    if importlib.util.find_spec("sigstore") is None:
        say("sig      not checked: sigstore is not installed (pip install sigstore)")
        return
    try:
        arena.certificates.check_signature(bundle)
    except arena.certificates.Invalid as error:
        refuse("the certificate's signature: %s" % error)
    except arena.certificates.Unavailable as error:
        say("sig      not checked: %s" % error)
    else:
        say("sig      verified: a run of certify.yml@main, on GitHub, for a public repo of a person")


def _statement_file(folder, challenge, say):
    """A note, not a refusal: the certificate pins the statement by hash, statement.lean is a copy."""
    statement = folder / "statement.lean"
    if not statement.is_file():
        say("note     statement.lean is missing: the arena's challenge text is the reference")
    elif statement.read_text() != challenge:
        say("note     statement.lean is not the arena's challenge text for this value (%d vs %d lines)"
            % (statement.read_text().count("\n"), challenge.count("\n")))


def _judged(folder, manifest, claim, say, refuse):
    """The judge's verdict: the receipt named in the manifest, else the certificate's own."""
    proofs = manifest["verify"].get("proofs") or []
    receipt = manifest["verify"].get("receipt")
    pin = (manifest["verify"].get("pins") or {}).get("toolchain")
    path = folder / receipt if receipt else None
    if path is not None and path.is_file():
        try:
            doc = json.loads(path.read_text())
        except ValueError as error:
            refuse("the judge receipt is not JSON: %s" % error)
            return
        verdicts = [doc[k] for k in proofs if isinstance(doc.get(k), dict)]
        for key in ("result", "verdict"):
            if isinstance(doc.get(key), dict):
                verdicts.insert(0, doc[key])
        if not verdicts:
            refuse("the judge receipt names no verdict for %s" % ", ".join(proofs))
            return
        for verdict in verdicts:
            if not verdict.get("accepted"):
                refuse("the judge did not accept the proof: %s"
                       % (verdict.get("reason") or verdict.get("details") or verdict))
                return
        say("judge    accepted: %s" % (verdicts[0].get("reason") or verdicts[0].get("details") or "no reason given"))
        axioms = doc.get("axioms")
        if axioms is None:
            say("axioms   the receipt names none: the gate cannot check them")
        else:
            beyond = [a for a in axioms if a not in STANDARD_AXIOMS]
            if beyond:
                refuse("depends on axioms [%s], beyond [%s]" % (", ".join(axioms), ", ".join(STANDARD_AXIOMS)))
            else:
                say("axioms   depends on axioms: [%s]" % ", ".join(axioms))
        if doc.get("toolchain") and pin and doc["toolchain"] != pin:
            refuse("the receipt was written with %s, the thread pins %s" % (doc["toolchain"], pin))
        return
    verdict = (claim.get("verdict") or "").strip()
    say("judge    no receipt%s; the certificate was signed for %r"
        % (" at " + receipt if receipt else " (verify.receipt is not set)", verdict))
    if not verdict:
        refuse("no judge receipt and no verdict in the certificate: run the judge first")
