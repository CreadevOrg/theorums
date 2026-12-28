"""Outlier robustness at 64D for the 64/77/85/93 B lanes.

Builds the deterministic synthetic outlier corpus (8 leading dimensions scaled 8x),
splits it 450/150 under seeds 7, 11 and 23, and compares identity and Hadamard
transforms. No network.

    python outlier_eval.py --out receipts/outlier.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from experiments.lane_real import evaluate_spec
from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

SEEDS = (7, 11, 23)
LANES = (
    "d4.v1.d64.b4.q8",
    "e8.v1.d64.b8.q4.r5",
    "e8.v1.d64.b8.q5.r5",
    "e8.v1.d64.b8.q6.r5",
    "e8.v1.d64.b8.q5.r6",
)
TRANSFORMS = ("identity", "hadamard")
TRANSFORM_SEED = 123


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    corpus = build_corpus(64, 600, clusters=8, seed=33, outlier_dims=8, outlier_scale=8.0)
    corpus_hash = hashlib.sha256(np.asarray(corpus, dtype="<f4").tobytes()).hexdigest()
    rows = []
    for seed in SEEDS:
        order = np.random.default_rng(seed).permutation(len(corpus))
        train, queries = corpus[order[:450]], corpus[order[450:]]
        for lane in LANES:
            for transform in TRANSFORMS:
                spec = LaneSpec.from_lane_id(lane)
                if transform != "identity":
                    spec = LaneSpec(
                        spec.kernel, spec.dim, spec.base_bits, spec.residual_bits,
                        transform=transform, transform_seed=TRANSFORM_SEED,
                    )
                metrics = evaluate_spec(spec, train, queries)
                rows.append({
                    "seed": seed,
                    "lane": lane,
                    "transform": transform,
                    "transform_seed": TRANSFORM_SEED if transform != "identity" else 0,
                    "bytes_per_code": metrics["bytes_per_code"],
                    "mse": metrics["mse"],
                    "recall_at_10": metrics["recall_at_10"],
                })

    summary = {}
    for lane in LANES:
        summary[lane] = {}
        for transform in TRANSFORMS:
            selected = [r for r in rows if r["lane"] == lane and r["transform"] == transform]
            summary[lane][transform] = {
                "bytes_per_code": selected[0]["bytes_per_code"],
                "recall_at_10": round(sum(r["recall_at_10"] for r in selected) / len(selected), 6),
                "mse": round(sum(r["mse"] for r in selected) / len(selected), 8),
                "per_seed": [r["recall_at_10"] for r in selected],
            }

    report = {
        "schema": "mycelium-lane-outlier@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": "0.5.1",
        "harness_version": "1",
        "corpus": {
            "generator": "mycelium.lane_lab.build_corpus",
            "dim": 64,
            "samples": 600,
            "clusters": 8,
            "generator_seed": 33,
            "outlier_dims": 8,
            "outlier_scale": 8.0,
            "hash": corpus_hash,
            "train": 450,
            "queries": 150,
            "split_seeds": list(SEEDS),
        },
        "transform_seed": TRANSFORM_SEED,
        "lanes": list(LANES),
        "rows": rows,
        "summary": summary,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for lane in LANES:
        h = summary[lane]["hadamard"]
        i = summary[lane]["identity"]
        print(f"{lane:<42}{h['bytes_per_code']:>3}B had={h['recall_at_10']:.6f} id={i['recall_at_10']:.6f} delta={h['recall_at_10']-i['recall_at_10']:+.6f}")


if __name__ == "__main__":
    main()
