"""Evaluate arbitrary LaneSpecs on the digits or text corpus at the pinned pin."""

from __future__ import annotations

import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from experiments.lane_real import evaluate_spec
from experiments.lane_second_corpus import load_digits_corpus, split as split_digits
from experiments.lane_text_corpus import embed_text, load_text_corpus, split_text
from mycelium.store.lane_spec import LaneSpec


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--corpus", choices=["digits", "text"], required=True)
    parser.add_argument("--lanes", required=True)
    parser.add_argument("--seeds", default="7,11,23")
    parser.add_argument("--transform", default="hadamard")
    parser.add_argument("--transform-seed", type=int, default=123)
    parser.add_argument("--dim", type=int, default=64)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    seeds = [int(value) for value in args.seeds.split(",") if value]
    lanes = [LaneSpec.from_lane_id(value) for value in args.lanes.split(",") if value]

    rows = []
    corpus = {}
    for seed in seeds:
        if args.corpus == "digits":
            embeddings, meta = load_digits_corpus()
            train, queries = split_digits(embeddings, 1197, 600, seed)
            info = {"dataset": meta, "train": len(train), "queries": len(queries), "seed": seed}
        else:
            chunks, meta = load_text_corpus()
            train_text, query_text = split_text(chunks, train_size=900, queries=300, seed=seed)
            train, queries = embed_text(train_text, query_text, dim=args.dim)
            info = {"dataset": meta, "train": len(train), "queries": len(queries), "seed": seed,
                    "embedding": f"tfidf(1,2)+truncated-svd-{args.dim}, normalized"}
        digest = hashlib.sha256(
            np.asarray(train, dtype=np.float32).tobytes()
            + np.asarray(queries, dtype=np.float32).tobytes()
        ).hexdigest()
        corpus[str(seed)] = {**info, "hash": digest}
        for lane in lanes:
            row = {
                "seed": seed,
                "lane_id": lane.lane_id(),
                "spec": lane.to_dict(),
                "spec_hash": lane.spec_hash(),
                "corpus_hash": digest,
                "transform": args.transform,
                "transform_seed": args.transform_seed,
            }
            try:
                row["metrics"] = evaluate_spec(lane, train, queries)
                row["status"] = "ok"
            except Exception as error:
                row["status"] = "failed"
                row["error"] = f"{type(error).__name__}: {error}"
            rows.append(row)

    report = {
        "schema": "mycelium-lane-generic-eval@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "corpus_name": args.corpus,
        "corpus": corpus,
        "transform": args.transform,
        "transform_seed": args.transform_seed,
        "seeds": seeds,
        "rows": rows,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for lane in lanes:
        metrics = [r["metrics"] for r in rows if r["lane_id"] == lane.lane_id() and r["status"] == "ok"]
        if metrics:
            print(
                f"{lane.lane_id()}: {metrics[0]['bytes_per_code']} B, "
                f"recall {np.mean([m['recall_at_10'] for m in metrics]):.6f}, "
                f"MSE {np.mean([m['mse'] for m in metrics]):.3e}"
            )


if __name__ == "__main__":
    main()
