"""Sweep the 56-lane grid on a registered profile with the pinned harness.

Run with PYTHONPATH pointing at numpy and the pinned checkout:

    PYTHONPATH=/workspace/pylibs python receipts/profile_sweep.py \
        --mycelium /workspace/mycelium --profile fixed-128 --out report.json

The metrics come from ``mycelium.lane_lab.evaluate_lane``; this script only
writes the ``mycelium-lane-sweep@1`` shape around them.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mycelium", required=True, help="pinned checkout")
    parser.add_argument("--profile", default="fixed-128")
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    sys.path.insert(0, str(Path(args.mycelium).resolve()))
    import mycelium
    from mycelium.lane_lab import build_profile, evaluate_lane, generate_specs, profile_info

    info = profile_info(args.profile)
    corpus = build_profile(args.profile)
    rows = []
    for spec in generate_specs(info["dim"]):
        rows.append(
            {
                "lane_id": spec.lane_id(),
                "spec": spec.to_dict(),
                "spec_hash": spec.spec_hash(),
                "corpus_hash": corpus["hash"],
                "code_version": mycelium.__version__,
                "harness_version": "1",
                "status": "ok",
                "metrics": evaluate_lane(spec, corpus),
            }
        )

    def dominates(left: dict, right: dict) -> bool:
        a, b = left["metrics"], right["metrics"]
        no_worse = (
            a["bytes_per_code"] <= b["bytes_per_code"]
            and a["mse"] <= b["mse"]
            and a["self_hit"] >= b["self_hit"]
        )
        strictly = (
            a["bytes_per_code"] < b["bytes_per_code"]
            or a["mse"] < b["mse"]
            or a["self_hit"] > b["self_hit"]
        )
        return no_worse and strictly

    passed = [row for row in rows if row["status"] == "ok"]
    frontier = [
        row
        for row in passed
        if not any(dominates(other, row) for other in passed if other is not row)
    ]
    frontier.sort(key=lambda row: (row["metrics"]["bytes_per_code"], row["metrics"]["mse"]))
    report = {
        "schema": "mycelium-lane-sweep@1",
        "harness_version": "1",
        "code_version": mycelium.__version__,
        "corpus": {
            "hash": corpus["hash"],
            "dim": corpus["dim"],
            "profile": args.profile,
            "train": corpus["train_count"],
            "queries": corpus["query_count"],
            "clusters": corpus["clusters"],
            "seed": corpus["seed"],
            "source": corpus["source"],
        },
        "candidates": len(rows),
        "passed": len(passed),
        "failed": len(rows) - len(passed),
        "pareto_count": len(frontier),
        "pareto": frontier,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"profile": args.profile, "candidates": len(rows),
                      "pareto": len(frontier), "out": args.out}, indent=2))


if __name__ == "__main__":
    main()
