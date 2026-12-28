"""Controlled 128D encode/decode/search latency for the 128/134/182 B lanes.

Loads SIFT-128 and MNIST-784, reduces each to 128D by PCA, applies the pinned
Hadamard transform, then times encode, decode and flat search over repeated runs.
No network.

    python latency_128.py --sift /workspace/data/sift-128.hdf5 \
        --mnist /workspace/data/mnist-784.hdf5 --out receipts/latency_128.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d128.b4.q8.t1-hadamard-s123",
    "e8.v1.d128.b8.q4.r4.t1-hadamard-s123",
    "e8.v1.d128.b8.q6.r5.t1-hadamard-s123",
)


def topk_block(base, queries, k=10, chunk=50):
    out = np.empty((len(queries), k), dtype=np.int64)
    base_sq = np.sum(base ** 2, axis=1)[None, :]
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        distances = np.sum(block ** 2, axis=1)[:, None] + base_sq - 2.0 * block @ base.T
        part = np.argpartition(distances, k, axis=1)[:, :k]
        order = np.argsort(np.take_along_axis(distances, part, axis=1), axis=1)
        out[start:start + chunk] = np.take_along_axis(part, order, axis=1)
    return out


def digest(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def load_corpus(path, pca_dim, train_n, query_n, seed):
    import h5py
    from sklearn.decomposition import PCA

    with h5py.File(path, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)
    rng = np.random.default_rng(seed)
    train = train_all[rng.permutation(len(train_all))[:train_n]]
    queries = test_all[rng.permutation(len(test_all))[:query_n]]
    pca = PCA(n_components=pca_dim, random_state=seed).fit(train)
    train = pca.transform(train)
    queries = pca.transform(queries)
    return {
        "train": train,
        "queries": queries,
        "hash": digest(train, queries),
        "pca_explained": float(pca.explained_variance_ratio_.sum()),
        "source": Path(path).name,
        "train_count": int(len(train)),
        "query_count": int(len(queries)),
        "seed": seed,
        "dim": pca_dim,
    }


def pct(values, p):
    return float(np.percentile(np.asarray(values, dtype=float), p))


def measure(spec, corpus, reps, warmup):
    transform = spec.make_transform()
    fitted = transform.forward(corpus["train"])
    query_vectors = transform.forward(corpus["queries"])
    truth = topk_block(fitted, query_vectors)
    codec = spec.make_codec()
    started = time.perf_counter()
    codec.fit(fitted)
    fit_ms = (time.perf_counter() - started) * 1000

    warm = fitted[: min(256, len(fitted))]
    for _ in range(warmup):
        codes = [codec.encode(vector) for vector in warm]
        [codec.decode(code) for code in codes]

    encode_ms, decode_ms, search_ms = [], [], []
    predicted = None
    decoded = None
    for _ in range(reps):
        started = time.perf_counter()
        codes = [codec.encode(vector) for vector in fitted]
        encode_ms.append((time.perf_counter() - started) * 1000)
        started = time.perf_counter()
        decoded = np.asarray([codec.decode(code) for code in codes])
        decode_ms.append((time.perf_counter() - started) * 1000)
        started = time.perf_counter()
        predicted = topk_block(decoded, query_vectors)
        search_ms.append((time.perf_counter() - started) * 1000)

    mse = float(np.mean(np.sum((fitted - decoded) ** 2, axis=1)))
    hits = sum(len(set(predicted[i]) & set(truth[i])) for i in range(len(query_vectors)))
    recall = hits / (len(query_vectors) * 10)
    return {
        "lane_id": spec.lane_id(),
        "spec_hash": spec.spec_hash(),
        "bytes_per_code": int(codec.nbytes),
        "mse": round(mse, 8),
        "recall_at_10": round(recall, 6),
        "fit_ms": round(fit_ms, 3),
        "reps": reps,
        "warmup": warmup,
        "encode_ms_p50": round(pct(encode_ms, 50), 3),
        "encode_ms_p95": round(pct(encode_ms, 95), 3),
        "decode_ms_p50": round(pct(decode_ms, 50), 3),
        "decode_ms_p95": round(pct(decode_ms, 95), 3),
        "search_ms_p50": round(pct(search_ms, 50), 3),
        "search_ms_p95": round(pct(search_ms, 95), 3),
        "encode_per_s_p50": round(1000.0 * len(fitted) / pct(encode_ms, 50), 1),
        "decode_per_s_p50": round(1000.0 * len(fitted) / pct(decode_ms, 50), 1),
        "raw_encode_ms": [round(v, 3) for v in encode_ms],
        "raw_decode_ms": [round(v, 3) for v in decode_ms],
        "raw_search_ms": [round(v, 3) for v in search_ms],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sift", required=True)
    parser.add_argument("--mnist", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--reps", type=int, default=9)
    parser.add_argument("--warmup", type=int, default=3)
    parser.add_argument("--transform-seed", type=int, default=123)
    args = parser.parse_args()

    corpora = {
        "sift-pca128": load_corpus(args.sift, 128, 10000, 1000, 7),
        "mnist-pca128": load_corpus(args.mnist, 128, 5000, 500, 7),
    }
    specs = [LaneSpec.from_lane_id(lane) for lane in LANES]
    results = {}
    for name, corpus in corpora.items():
        results[name] = {}
        for spec in specs:
            row = measure(spec, corpus, args.reps, args.warmup)
            results[name][row["lane_id"]] = row
            print(
                f"{name:<12} {row['lane_id']:<44} {row['bytes_per_code']:>3}B "
                f"rec={row['recall_at_10']:.6f} enc={row['encode_ms_p50']:>7.2f}ms "
                f"dec={row['decode_ms_p50']:>6.2f}ms search={row['search_ms_p50']:>7.2f}ms"
            )

    report = {
        "schema": "mycelium-lane-latency@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": "0.5.1",
        "harness_version": "1",
        "transform": "hadamard",
        "transform_seed": args.transform_seed,
        "reps": args.reps,
        "warmup": args.warmup,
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
