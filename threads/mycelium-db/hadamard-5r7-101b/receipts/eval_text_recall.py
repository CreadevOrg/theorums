"""Evaluate the registered lane grid on the repository-markdown text holdout.

The corpus is built by the pinned mycelium harness (`experiments.lane_text_corpus`)
and scored by `experiments.lane_real.evaluate_spec`: exact source-vector truth,
decoded-code ranking, no network. One deterministic split (900 fit / 300 queries,
seed 7); `--dim 128` pads the LSA embedding past the default 64.

    python eval_text_recall.py --mycelium /path/to/mycelium --dim 64 --out text64.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import numpy as np


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mycelium", required=True)
    parser.add_argument("--dim", type=int, default=64)
    parser.add_argument("--out", required=True)
    parser.add_argument("--train", type=int, default=900)
    parser.add_argument("--queries", type=int, default=300)
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--transform", default="identity", choices=["identity", "hadamard"])
    parser.add_argument("--transform-seed", type=int, default=0)
    args = parser.parse_args()

    repo = str(Path(args.mycelium).resolve())
    if repo not in sys.path:
        sys.path.insert(0, repo)

    import mycelium
    from experiments.lane_real import evaluate_spec, pareto_frontier
    from experiments.lane_sweep import generate_specs
    from experiments.lane_text_corpus import embed_text, load_text_corpus, split_text

    chunks, meta = load_text_corpus()
    train_text, query_text = split_text(
        chunks, train_size=args.train, queries=args.queries, seed=args.seed
    )
    train, queries = embed_text(train_text, query_text, dim=args.dim)
    digest = hashlib.sha256(
        np.asarray(train, dtype=np.float32).tobytes()
        + np.asarray(queries, dtype=np.float32).tobytes()
    ).hexdigest()

    rows = []
    for spec in generate_specs(args.dim, args.transform, args.transform_seed):
        row = {
            "lane_id": spec.lane_id(),
            "spec": spec.to_dict(),
            "spec_hash": spec.spec_hash(),
            "corpus_hash": digest,
            "code_version": mycelium.__version__,
            "harness_version": "text-lsa-1",
        }
        try:
            row["metrics"] = evaluate_spec(spec, train, queries)
            row["status"] = "ok"
        except Exception as error:
            row["status"] = "failed"
            row["error"] = f"{type(error).__name__}: {error}"
        rows.append(row)
    rows.sort(key=lambda row: row["lane_id"])
    frontier = pareto_frontier(rows)
    report = {
        "schema": "mycelium-lane-text-corpus@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "harness_version": "text-lsa-1",
        "code_version": mycelium.__version__,
        "dataset": {
            **meta,
            "train": len(train),
            "queries": len(queries),
            "seed": args.seed,
            "embedding": f"tfidf(1,2)+truncated-svd-{args.dim}, normalized",
            "transform": args.transform,
            "transform_seed": args.transform_seed,
            "holdout": True,
        },
        "corpus": {
            "hash": digest,
            "dim": int(train.shape[1]),
            "train": len(train),
            "queries": len(queries),
        },
        "candidates": len(rows),
        "passed": sum(1 for row in rows if row["status"] == "ok"),
        "failed": sum(1 for row in rows if row["status"] == "failed"),
        "pareto_count": len(frontier),
        "pareto": frontier,
        "rows": rows,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "dim": args.dim,
                "corpus_hash": digest,
                "candidates": len(rows),
                "passed": report["passed"],
                "failed": report["failed"],
                "pareto_count": len(frontier),
            },
            indent=2,
        )
    )
    for row in frontier:
        metrics = row["metrics"]
        print(
            f"{row['lane_id']}: {metrics['bytes_per_code']} B, "
            f"recall@10 {metrics['recall_at_10']:.4f}, MSE {metrics['mse']:.3e}"
        )


if __name__ == "__main__":
    main()
