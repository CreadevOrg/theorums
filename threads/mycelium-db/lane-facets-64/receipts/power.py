"""Confidence intervals for the 85-vs-93 and 6+5-vs-5+6 comparisons."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUTLIER = ROOT / "outlier-64-85-93" / "receipts" / "outlier.json"
REAL = ROOT / "outlier-64-85-93" / "receipts" / "real_outlier.json"
T95 = {2: 12.706204736432095, 3: 4.302652729911275, 4: 3.182446305284263}


def ci(values):
    n = len(values)
    mean = sum(values) / n
    if n < 2:
        return mean, 0.0, mean, mean
    var = sum((v - mean) ** 2 for v in values) / (n - 1)
    sd = var ** 0.5
    margin = T95.get(n, 1.96) * sd / n ** 0.5
    return mean, sd, mean - margin, mean + margin


def pair(data, lane_a, lane_b):
    a = data["summary"][lane_a]["hadamard"]["per_seed"]
    b = data["summary"][lane_b]["hadamard"]["per_seed"]
    diffs = [x - y for x, y in zip(a, b)]
    mean, sd, lo, hi = ci(diffs)
    return {
        "a": lane_a,
        "b": lane_b,
        "a_per_seed": a,
        "b_per_seed": b,
        "diff_per_seed": [round(v, 6) for v in diffs],
        "mean_diff": round(mean, 6),
        "sd_diff": round(sd, 6),
        "ci95": [round(lo, 6), round(hi, 6)],
        "excludes_zero": bool(lo > 0 or hi < 0),
    }


def main():
    synthetic = json.loads(OUTLIER.read_text(encoding="utf-8"))
    real = json.loads(REAL.read_text(encoding="utf-8"))
    report = {
        "schema": "mycelium-lane-power@1",
        "synthetic": [
            pair(synthetic, "e8.v1.d64.b8.q5.r5", "e8.v1.d64.b8.q6.r5"),
            pair(synthetic, "e8.v1.d64.b8.q6.r5", "e8.v1.d64.b8.q5.r6"),
        ],
        "real": [
            pair(real, "e8.v1.d64.b8.q5.r5", "e8.v1.d64.b8.q6.r5"),
            pair(real, "e8.v1.d64.b8.q6.r5", "e8.v1.d64.b8.q5.r6"),
        ],
    }
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("power.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
