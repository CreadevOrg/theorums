"""One-million-code scale pilot at 64D, chunked truth and recall."""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
)


def topk(distances, k):
    part = np.argpartition(distances, k, axis=1)[:, :k]
    return np.take_along_axis(
        part, np.argsort(np.take_along_axis(distances, part, axis=1), axis=1), axis=1
    )


def truth_topk(base, queries, k, chunk=20):
    out = np.empty((len(queries), k), dtype=np.int64)
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        distances = (
            np.sum(block ** 2, axis=1)[:, None]
            + np.sum(base ** 2, axis=1)[None, :]
            - 2.0 * block @ base.T
        )
        out[start:start + chunk] = topk(distances, k)
    return out


def recall_chunked(base, queries, truth, k, chunk=20):
    hits = 0
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        distances = (
            np.sum(block ** 2, axis=1)[:, None]
            + np.sum(base ** 2, axis=1)[None, :]
            - 2.0 * block @ base.T
        )
        predicted = topk(distances, k)
        expected = truth[start:start + chunk, :k]
        hits += sum(
            len(set(predicted[row]) & set(expected[row]))
            for row in range(len(block))
        )
    return hits / (len(queries) * k)


def main():
    started = time.perf_counter()
    corpus = build_corpus(64, 1_001_000, clusters=256, seed=3301)
    train, queries = corpus[:1_000_000], corpus[1_000_000:]
    corpus_ms = (time.perf_counter() - started) * 1000
    rows = []
    for lane in LANES:
        spec = LaneSpec.from_lane_id(lane)
        transform = spec.make_transform()
        fitted = transform.forward(train)
        query_vectors = transform.forward(queries)
        codec = spec.make_codec()
        started = time.perf_counter()
        codec.fit(fitted)
        fit_ms = (time.perf_counter() - started) * 1000
        started = time.perf_counter()
        codes = [codec.encode(vector) for vector in fitted]
        encode_ms = (time.perf_counter() - started) * 1000
        started = time.perf_counter()
        decoded = np.asarray([codec.decode(code) for code in codes])
        decode_ms = (time.perf_counter() - started) * 1000
        started = time.perf_counter()
        truth = truth_topk(fitted, query_vectors, 10)
        truth_ms = (time.perf_counter() - started) * 1000
        started = time.perf_counter()
        recall = recall_chunked(decoded, query_vectors, truth, 10)
        search_ms = (time.perf_counter() - started) * 1000
        rows.append({
            "lane": lane,
            "bytes_per_code": int(codec.nbytes),
            "train": int(len(fitted)),
            "queries": int(len(query_vectors)),
            "index_bytes": int(len(codes) * codec.nbytes),
            "fit_ms": round(fit_ms, 2),
            "encode_ms": round(encode_ms, 2),
            "decode_ms": round(decode_ms, 2),
            "truth_ms": round(truth_ms, 2),
            "search_ms": round(search_ms, 2),
            "recall_at_10": round(recall, 6),
        })
        del fitted, query_vectors, codes, decoded, truth
    report = {
        "schema": "mycelium-scale-1m@1",
        "corpus": {"source": "build_corpus(64,1001000,clusters=256,seed=3301)", "train": 1000000, "queries": 1000, "dim": 64, "corpus_ms": round(corpus_ms, 2)},
        "rows": rows,
    }
    Path("receipts/scale_1m.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
