"""Real-corpus recall@10 for selected lanes, using the pinned codec.

The corpus is an ann-benchmarks HDF5 (`train`, `test`), optionally reduced by PCA and
L2-normalised. Truth is the exact top-10 of the transformed vectors. Recall is the mean
overlap between the true top-10 and the top-10 of the decoded vectors, the same definition
`experiments.lane_real.evaluate_spec` uses. No network.

    python real_eval.py --hdf5 sift-128.hdf5 --pca 64 --train 10000 --queries 1000 \
        --seed 7 --lanes e8.v1.d64.b8.q6.r5,e8.v1.d64.b8.q4.r7 --out out.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np


def topk(distances, k=10):
    if distances.shape[1] <= k:
        return np.argsort(distances, axis=1)[:, :k]
    part = np.argpartition(distances, k, axis=1)[:, :k]
    order = np.argsort(np.take_along_axis(distances, part, axis=1), axis=1)
    return np.take_along_axis(part, order, axis=1)


def topk_block(base, queries, k=10, chunk=50):
    out = np.empty((len(queries), k), dtype=np.int64)
    base_sq = np.sum(base ** 2, axis=1)[None, :]
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        distances = np.sum(block ** 2, axis=1)[:, None] + base_sq - 2.0 * block @ base.T
        out[start:start + chunk] = topk(distances, k)
    return out


def digest(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--hdf5", required=True)
    parser.add_argument("--pca", type=int, default=0)
    parser.add_argument("--normalize", action="store_true")
    parser.add_argument("--train", type=int, default=2000)
    parser.add_argument("--queries", type=int, default=300)
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--lanes", default="")
    parser.add_argument("--transform", default="identity", choices=["identity", "hadamard"])
    parser.add_argument("--transform-seed", type=int, default=0)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    import h5py
    import mycelium
    from experiments.lane_sweep import generate_specs
    from mycelium.store.lane_spec import LaneSpec

    with h5py.File(args.hdf5, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)

    rng = np.random.default_rng(args.seed)
    train = train_all[rng.permutation(len(train_all))[: args.train]]
    queries = test_all[rng.permutation(len(test_all))[: args.queries]]

    explained = None
    if args.pca:
        from sklearn.decomposition import PCA

        pca = PCA(n_components=args.pca, random_state=args.seed).fit(train)
        train = pca.transform(train)
        queries = pca.transform(queries)
        explained = float(pca.explained_variance_ratio_.sum())
    if args.normalize:
        train = train / np.maximum(np.linalg.norm(train, axis=1, keepdims=True), 1e-12)
        queries = queries / np.maximum(np.linalg.norm(queries, axis=1, keepdims=True), 1e-12)

    dim = int(train.shape[1])
    specs = (
        [LaneSpec.from_lane_id(lane) for lane in args.lanes.split(",") if lane]
        if args.lanes
        else list(generate_specs(dim))
    )
    if args.transform != "identity":
        from dataclasses import replace

        specs = [
            replace(
                spec,
                transform=args.transform,
                transform_seed=args.transform_seed,
            )
            for spec in specs
        ]
    rows = []
    for spec in specs:
        transform = spec.make_transform()
        fitted = transform.forward(train)
        query_vectors = transform.forward(queries)
        truth = topk_block(fitted, query_vectors)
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
        mse = float(np.mean(np.sum((fitted - decoded) ** 2, axis=1)))
        predicted = topk_block(decoded, query_vectors)
        hits = sum(len(set(predicted[i]) & set(truth[i])) for i in range(len(query_vectors)))
        rows.append(
            {
                "lane_id": spec.lane_id(),
                "spec_hash": spec.spec_hash(),
                "bytes_per_code": int(codec.nbytes),
                "mse": round(mse, 8),
                "recall_at_10": round(hits / (len(query_vectors) * 10), 6),
                "query_count": int(len(query_vectors)),
                "fit_ms": round(fit_ms, 2),
                "encode_ms": round(encode_ms, 2),
                "decode_ms": round(decode_ms, 2),
            }
        )

    report = {
        "schema": "mycelium-lane-real-recall@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": mycelium.__version__,
        "harness_version": "1",
        "corpus": {
            "source": Path(args.hdf5).name,
            "train": args.train,
            "queries": args.queries,
            "dim": dim,
            "seed": args.seed,
            "hash": digest(train, queries),
            "pca": args.pca,
            "pca_explained_variance": explained,
            "normalized": args.normalize,
            "transform": args.transform,
            "transform_seed": args.transform_seed,
        },
        "lanes": rows,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("corpus", report["corpus"]["hash"][:12], "dim", dim, "lanes", len(rows))
    for row in sorted(rows, key=lambda item: (item["bytes_per_code"], -item["recall_at_10"])):
        print(
            f"  {row['lane_id']:<26}{row['bytes_per_code']:>4}B "
            f"rec {row['recall_at_10']:.4f} mse {row['mse']:.3e}"
        )


if __name__ == "__main__":
    main()
