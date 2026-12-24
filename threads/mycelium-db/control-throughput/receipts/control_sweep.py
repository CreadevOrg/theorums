"""Sweep with a control run, a stated budget, and per-lane throughput.

Re-runs the default (e8 6+5) inside the sweep and asserts it matches the pinned baseline from
the committed fixed-384 report. Records the grid extent, the number of candidates, and encode/
decode/search throughput per lane. No network.

    python control_sweep.py --out report.json
"""
from __future__ import annotations
import argparse, json, statistics
from pathlib import Path
import numpy as np
from mycelium.lane_lab import build_profile, evaluate_lane
from mycelium.store.lane_spec import LaneSpec

PROFILE = "fixed-384"
BASELINE = {"bytes_per_code": 538, "mse": 0.00018681, "recall_at_10": 0.99375}
REPEATS = 5


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    corpus = build_profile(PROFILE)
    dim = corpus["dim"]
    grid = [("d4", b, 0) for b in range(2, 9)]
    grid += [("e8", base, residual) for base in range(5, 9) for residual in range(4, 8)]
    rows = []
    for kernel, base, residual in grid:
        spec = LaneSpec(kernel, dim, base, residual)
        samples = [evaluate_lane(spec, corpus) for _ in range(REPEATS)]
        m = samples[0]
        med = lambda key: statistics.median(s[key] for s in samples)
        enc_ms, dec_ms, search_ms = med("encode_ms"), med("decode_ms"), med("search_ms")
        rows.append({
            "lane_id": spec.lane_id(),
            "bytes_per_code": int(m["bytes_per_code"]),
            "mse": m["mse"],
            "recall_at_10": m.get("recall_at_10"),
            "encode_ms": round(enc_ms, 3),
            "decode_ms": round(dec_ms, 3),
            "search_ms": round(search_ms, 3),
            "encode_per_s": round(1000.0 * corpus["train_count"] / enc_ms, 1) if enc_ms else None,
            "decode_per_s": round(1000.0 * corpus["train_count"] / dec_ms, 1) if dec_ms else None,
        })
    control_row = next(r for r in rows if r["lane_id"] == "e8.v1.d384.b8.q6.r5")
    control = {
        "lane": control_row["lane_id"],
        "expected": BASELINE,
        "measured": {k: control_row[k] for k in BASELINE},
        "passed": (control_row["bytes_per_code"] == BASELINE["bytes_per_code"]
                   and abs(control_row["mse"] - BASELINE["mse"]) <= 1e-6 * BASELINE["mse"]
                   and control_row["recall_at_10"] == BASELINE["recall_at_10"]),
    }
    report = {
        "schema": "mycelium-lane-control-sweep@1",
        "harness_version": "1",
        "code_version": "0.4.0",
        "corpus": {"hash": corpus["hash"], "dim": dim, "profile": PROFILE,
                   "train": corpus["train_count"], "queries": corpus["query_count"],
                   "seed": corpus["seed"], "source": corpus["source"]},
        "coverage": {
            "candidates": len(rows),
            "repeats_for_timing": REPEATS,
            "seeds": [corpus["seed"]],
            "grid": {"kernel": ["d4", "e8"], "d4_bits": [2, 8],
                     "e8_base_bits": [5, 8], "e8_residual_bits": [4, 7], "dim": dim},
            "note": "fixed profile is deterministic; seeds list the profile seed only",
        },
        "control": control,
        "lanes": rows,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print("control passed:", control["passed"])
    for r in sorted(rows, key=lambda r: -r["encode_per_s"]):
        print(f"  {r['lane_id']:<24}{r['bytes_per_code']:>5}B rec={r['recall_at_10']} enc={r['encode_per_s']:>9}/s dec={r['decode_per_s']:>9}/s")


if __name__ == "__main__":
    main()
