"""Streaming add/delete with a fixed versus refit compact codec at 64D."""

from __future__ import annotations

import json
import time
from pathlib import Path
import tempfile

import numpy as np

from mycelium import MyceliumDB

DIM = 64


def recall(db, queries, truth, k=10):
    position = {key: index for index, key in enumerate(db.keys())}
    hits = 0
    for row, query in enumerate(queries):
        found = {position[match.key] for match in db.search(query, k=k, source="codes")}
        hits += len(found & set(truth[row].tolist()))
    return hits / (len(queries) * k)


def truth_topk(vectors, queries, k=10):
    out = []
    for query in queries:
        out.append(np.argsort(((vectors - query) ** 2).sum(axis=1))[:k])
    return out


def run(policy, tight, far, queries, path):
    with np.errstate(all="ignore"):
        db = MyceliumDB.open(
            path,
            dim=DIM,
            compact=True,
            auto_flush=False,
            compact_codec="packed-residual-e8",
            compact_bits=6,
            residual_bits=5,
            fit_policy=policy,
            log=False,
        )
        keys_tight = [f"t{index:05d}" for index in range(len(tight))]
        keys_far = [f"f{index:05d}" for index in range(len(far))]
        started = time.perf_counter()
        db.put_many(keys_tight, tight, [{} for _ in tight])
        db.flush()
        initial_ms = (time.perf_counter() - started) * 1000
        initial_truth = truth_topk(tight, queries["tight"])
        initial_recall = recall(db, queries["tight"], initial_truth)

        started = time.perf_counter()
        db.put_many(keys_far, far, [{} for _ in far])
        db.flush()
        add_ms = (time.perf_counter() - started) * 1000
        all_vectors = np.vstack([tight, far])
        mixed = np.vstack([queries["tight"], queries["far"]])
        mixed_truth = truth_topk(all_vectors, mixed)
        mixed_recall = recall(db, mixed, mixed_truth)

        started = time.perf_counter()
        db.delete_many(keys_far)
        db.flush()
        delete_ms = (time.perf_counter() - started) * 1000
        after_delete = recall(db, queries["tight"], initial_truth)
        stats = db.stats()
        db.close()
    return {
        "policy": policy,
        "initial_ms": round(initial_ms, 2),
        "add_ms": round(add_ms, 2),
        "delete_ms": round(delete_ms, 2),
        "initial_recall_at_10": round(initial_recall, 6),
        "mixed_recall_at_10": round(mixed_recall, 6),
        "after_delete_recall_at_10": round(after_delete, 6),
        "fit_generation": stats.get("fit_generation"),
        "fit_receipt": stats.get("fit_receipt"),
    }


def main():
    rng = np.random.default_rng(3301)
    tight = rng.normal(0.0, 0.05, size=(500, DIM))
    far = rng.normal(1.0, 0.005, size=(500, DIM))
    queries = {
        "tight": tight[:100].copy(),
        "far": far[:100].copy(),
    }
    rows = []
    with tempfile.TemporaryDirectory(prefix="mycelium-stream-") as directory:
        for policy in ("ignore", "refit"):
            rows.append(run(policy, tight, far, queries, Path(directory) / f"{policy}.myc"))
    report = {
        "schema": "mycelium-streaming@1",
        "corpus": {"tight": "N(0,0.05), 500x64", "far": "N(1,0.005), 500x64", "seed": 3301, "queries": 200},
        "codec": "packed-residual-e8 6+5",
        "rows": rows,
    }
    Path("receipts/streaming.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
