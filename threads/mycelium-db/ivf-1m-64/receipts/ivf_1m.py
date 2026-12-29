"""IVF/nprobe sweep at 1M 64D codes, exact rerank."""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.ivf import D4IVFPQIndex
from mycelium.store.lane_spec import LaneSpec


def topk(distances, k):
    part = np.argpartition(distances, k)[:k]
    return part[np.argsort(distances[part])]


def truth_topk(base, queries, k, chunk=20):
    out = np.empty((len(queries), k), dtype=np.int64)
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        distances = (
            np.sum(block ** 2, axis=1)[:, None]
            + np.sum(base ** 2, axis=1)[None, :]
            - 2.0 * block @ base.T
        )
        out[start:start + chunk] = np.asarray([topk(row, k) for row in distances])
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--train", type=int, default=1_000_000)
    parser.add_argument("--queries", type=int, default=1000)
    parser.add_argument("--nlist", type=int, default=4096)
    parser.add_argument("--candidates", type=int, default=300)
    parser.add_argument("--add-chunk", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--nprobes", default="1,2,4,8,16,32,64")
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    started = time.perf_counter()
    corpus = build_corpus(64, args.train + args.queries, clusters=256, seed=3301)
    train, queries = corpus[: args.train], corpus[args.train :]
    corpus_ms = (time.perf_counter() - started) * 1000
    spec = LaneSpec.from_lane_id("d4.v1.d64.b4.q8.t1-hadamard-s123")
    transform = spec.make_transform()
    fitted = transform.forward(train)
    fitted_queries = transform.forward(queries)

    started = time.perf_counter()
    truth = truth_topk(fitted, fitted_queries, 10)
    truth_ms = (time.perf_counter() - started) * 1000

    started = time.perf_counter()
    index = D4IVFPQIndex(
        dim=64,
        nlist=args.nlist,
        nprobe=1,
        candidates=args.candidates,
        seed=args.seed,
        train_sample=10000,
    )
    index.fit(fitted)
    fit_ms = (time.perf_counter() - started) * 1000
    started = time.perf_counter()
    for start in range(0, len(fitted), args.add_chunk):
        index.add(fitted[start : start + args.add_chunk], keep_vectors=True)
    add_ms = (time.perf_counter() - started) * 1000

    rows = []
    for nprobe in [int(value) for value in args.nprobes.split(",") if value]:
        hits = 0
        scanned = 0
        started = time.perf_counter()
        for row, query in enumerate(fitted_queries):
            found, _ = index.search(query, k=10, nprobe=nprobe, candidates=args.candidates)
            hits += len(set(found) & set(truth[row].tolist()))
            scanned += index.last_scanned
        elapsed_ms = (time.perf_counter() - started) * 1000
        rows.append({
            "nprobe": nprobe,
            "recall_at_10": round(hits / (len(fitted_queries) * 10), 6),
            "mean_scanned": round(scanned / len(fitted_queries), 2),
            "search_ms": round(elapsed_ms, 2),
            "per_query_ms": round(elapsed_ms / len(fitted_queries), 3),
        })

    def _nbytes(chunks):
        return int(sum(getattr(chunk, "nbytes", 0) for chunk in chunks))

    memory = {
        "code_bytes": _nbytes(index._code_chunks),
        "vector_bytes": _nbytes(index._vector_chunks),
        "decoded_bytes": _nbytes(index._decoded_chunks),
        "q8_bytes": int(getattr(index._decoded_q8, "nbytes", 0) or 0),
        "scale_bytes": int(getattr(index._decoded_scale, "nbytes", 0) or 0),
    }
    memory["total_bytes"] = sum(memory.values())

    report = {
        "schema": "mycelium-ivf-1m@1",
        "corpus": {"source": f"build_corpus(64,{args.train + args.queries},clusters=256,seed=3301)", "train": args.train, "queries": args.queries, "dim": 64, "corpus_ms": round(corpus_ms, 2)},
        "index": {"kind": "d4-ivf-pq", "nlist": args.nlist, "candidates": args.candidates, "train_sample": 10000, "seed": args.seed, "add_chunk": args.add_chunk},
        "memory": memory,
        "fit_ms": round(fit_ms, 2),
        "add_ms": round(add_ms, 2),
        "truth_ms": round(truth_ms, 2),
        "rows": rows,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
