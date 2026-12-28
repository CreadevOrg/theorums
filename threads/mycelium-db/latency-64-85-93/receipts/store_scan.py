"""Stored-code flat scan at 64D through the compact store.

Builds a temporary compact store per lane, then runs the store's real
``flat`` search path (source="codes") over repeated passes. Records the
deterministic candidate/byte counters and the wall search time.

    python store_scan.py --sift /workspace/data/sift-128.hdf5 \
        --mnist /workspace/data/mnist-784.hdf5 --out receipts/store_scan.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mycelium.lane_store import evaluate_store_lane
from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
)


def digest(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def load_corpus(path, train_n, query_n, seed):
    import h5py
    from sklearn.decomposition import PCA

    with h5py.File(path, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)
    rng = np.random.default_rng(seed)
    train = train_all[rng.permutation(len(train_all))[:train_n]]
    queries = test_all[rng.permutation(len(test_all))[:query_n]]
    pca = PCA(n_components=64, random_state=seed).fit(train)
    train = pca.transform(train)
    queries = pca.transform(queries)
    return {
        "train": train,
        "queries": queries,
        "self_queries": False,
        "hash": digest(train, queries),
        "source": Path(path).name,
        "train_count": int(len(train)),
        "query_count": int(len(queries)),
        "seed": seed,
        "dim": 64,
        "pca_explained": float(pca.explained_variance_ratio_.sum()),
    }


def pct(values, p):
    return float(np.percentile(np.asarray(values, dtype=float), p))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sift", required=True)
    parser.add_argument("--mnist", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--reps", type=int, default=5)
    args = parser.parse_args()

    corpora = {
        "sift-pca64": load_corpus(args.sift, 10000, 1000, 7),
        "mnist-pca64": load_corpus(args.mnist, 5000, 500, 7),
    }
    specs = [LaneSpec.from_lane_id(lane) for lane in LANES]
    results = {}
    for name, corpus in corpora.items():
        results[name] = {}
        for spec in specs:
            rows = []
            for _ in range(args.reps):
                rows.append(evaluate_store_lane(spec, corpus))
            first = rows[0]
            search = [row["search_ms"] for row in rows]
            results[name][spec.lane_id()] = {
                "bytes_per_code": first["bytes_per_code"],
                "recall_at_10": first["recall_at_10"],
                "mse": first["mse"],
                "candidates_scanned": first["candidates_scanned"],
                "bytes_read": first["bytes_read"],
                "reps": args.reps,
                "search_ms_p50": round(pct(search, 50), 3),
                "search_ms_p95": round(pct(search, 95), 3),
                "raw_search_ms": [round(value, 3) for value in search],
            }
            row = results[name][spec.lane_id()]
            print(
                f"{name:<12} {spec.lane_id():<44} {row['bytes_per_code']:>3}B "
                f"read={row['bytes_read']/1e6:>6.2f}MB search={row['search_ms_p50']:>8.2f}ms "
                f"rec={row['recall_at_10']:.6f}"
            )

    report = {
        "schema": "mycelium-lane-store-scan@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": "0.5.1",
        "harness_version": "1",
        "search_policy": "flat/source=codes",
        "reps": args.reps,
        "corpora": {
            name: {
                "source": corpus["source"],
                "hash": corpus["hash"],
                "dim": corpus["dim"],
                "train": corpus["train_count"],
                "queries": corpus["query_count"],
                "seed": corpus["seed"],
                "pca_explained": round(corpus["pca_explained"], 6),
            }
            for name, corpus in corpora.items()
        },
        "lanes": [spec.lane_id() for spec in specs],
        "results": results,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
