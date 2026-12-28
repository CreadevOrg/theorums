"""Real heavy-tailed text corpus at 64D: AG News LSA.

AG News title+description, TF-IDF 1-2 grams, 64D SVD, L2-normalised. This is a
real corpus with natural heavy-tailed coordinates, not an injected outlier
fixture. Measures identity vs Hadamard for the 64/77/85/93 B lanes.

    python real_outlier.py --csv /workspace/data/ag_news_train.csv \
        --out receipts/real_outlier.json
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import numpy as np
from scipy.stats import kurtosis

from experiments.lane_real import evaluate_spec
from experiments.lane_text_corpus import embed_text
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


def load_texts(path, limit=20000):
    texts = []
    with Path(path).open(encoding="utf-8", newline="") as handle:
        for row in csv.reader(handle):
            if len(row) < 3:
                continue
            texts.append((row[1] + ". " + row[2]).replace("\\", " "))
            if len(texts) >= limit:
                break
    return texts


def digest(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--csv", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--train", type=int, default=3000)
    parser.add_argument("--queries", type=int, default=600)
    args = parser.parse_args()

    texts = load_texts(args.csv)
    rows = []
    corpora = {}
    for seed in SEEDS:
        order = np.random.default_rng(seed).permutation(len(texts))
        picked = [texts[index] for index in order[: args.train + args.queries]]
        train_text, query_text = picked[: args.train], picked[args.train:]
        train, queries = embed_text(train_text, query_text, 64)
        var = train.var(axis=0)
        top = np.argsort(var)[::-1][:8]
        corpora[str(seed)] = {
            "hash": digest(train, queries),
            "text_sha256": hashlib.sha256("\n".join(picked).encode("utf-8")).hexdigest(),
            "train": int(len(train)),
            "queries": int(len(queries)),
            "dim": 64,
            "top8_variance_share": round(float(var[top].sum() / var.sum()), 6),
            "max_kurtosis": round(float(kurtosis(train, axis=0).max()), 4),
            "top8_mean_kurtosis": round(float(kurtosis(train[:, top], axis=0).mean()), 4),
            "max_over_median_std": round(float(np.sqrt(var).max() / np.median(np.sqrt(var))), 4),
        }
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
        "schema": "mycelium-lane-real-outlier@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": "0.5.1",
        "harness_version": "1",
        "corpus": {
            "source": "ag-news-lsa",
            "csv": Path(args.csv).name,
            "train": args.train,
            "queries": args.queries,
            "dim": 64,
            "split_seeds": list(SEEDS),
            "splits": corpora,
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
