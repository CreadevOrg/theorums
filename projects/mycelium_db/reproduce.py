"""Recompute a lane_sweep proposal on the pinned corpus, inside a mycelium checkout.

Run by ``arena.py`` with the mycelium checkout as the working directory and on
``PYTHONPATH``. It imports the pinned harness unchanged, rebuilds the corpus from
the report's own parameters, re-runs the proposal's spec, and compares the three
deterministic metrics (bytes, MSE, self-hit) to the proposal. Timing fields are
not compared: they are wall-clock and never reproduce.

    python reproduce.py --proposal proposal.json --report report.json

Exit 0 when the numbers reproduce, 1 when they do not. MSE uses a relative
tolerance because a different BLAS or numpy build shifts the last bits of a
near-zero reconstruction error; bytes and self-hit are exact.
"""

from __future__ import annotations

import argparse
import json
import math
import sys


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--proposal", required=True)
    parser.add_argument("--report", required=True)
    parser.add_argument("--mse-rtol", type=float, default=1e-3)
    args = parser.parse_args(argv)

    from experiments.lane_sweep import build_corpus, corpus_hash, run_spec
    from mycelium.store.lane_spec import LaneSpec

    proposal = json.load(open(args.proposal, encoding="utf-8"))
    report = json.load(open(args.report, encoding="utf-8"))

    corpus_spec = report["corpus"]
    corpus = build_corpus(
        corpus_spec["dim"],
        corpus_spec["samples"],
        corpus_spec["clusters"],
        corpus_spec["seed"],
        outlier_dims=corpus_spec.get("outlier_dims", 0),
        outlier_scale=corpus_spec.get("outlier_scale", 1.0),
    )
    digest = corpus_hash(corpus)
    errors = []
    if digest != corpus_spec["hash"]:
        errors.append("corpus drifted: rebuilt %s, report pins %s" % (digest, corpus_spec["hash"]))

    lane = LaneSpec.from_dict(proposal["spec"])
    if lane.spec_hash() != proposal["spec_hash"]:
        errors.append("spec_hash does not match the canonical spec")

    measured = run_spec(lane, corpus)
    expected = proposal["metrics"]
    checks = {"bytes_per_code": int(measured["bytes_per_code"]) == int(expected["bytes_per_code"]),
              "mse": math.isclose(measured["mse"], expected["mse"], rel_tol=args.mse_rtol, abs_tol=1e-12),
              "self_hit": math.isclose(measured["self_hit"], expected["self_hit"], abs_tol=1e-9)}
    for name, ok in checks.items():
        if not ok:
            errors.append("%s did not reproduce: measured %r, proposal %r"
                          % (name, measured[name], expected[name]))

    receipt = {
        "schema": "mycelium-lane-reproduction@1",
        "lane_id": lane.lane_id(),
        "corpus_hash": digest,
        "mse_rtol": args.mse_rtol,
        "measured": {k: measured[k] for k in ("bytes_per_code", "mse", "self_hit")},
        "expected": {k: expected[k] for k in ("bytes_per_code", "mse", "self_hit")},
        "checks": checks,
        "reproduced": not errors,
        "errors": errors,
    }
    print(json.dumps(receipt, indent=2))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
