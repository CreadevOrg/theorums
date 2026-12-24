"""Real 128D recall on SIFT-128 (ann-benchmarks), for the kernel question.

Loads a deterministic subset of SIFT-128 (uint8 image descriptors, L2), computes the
true top-10 once in query chunks (to bound memory), then evaluates every lane in
``generate_specs(128)`` (d4 q2..q8 and residual-e8 base/residual 2..8) with the same
recall@10 definition as ``experiments.lane_real.evaluate_spec``: hits between the true
top-10 and the decoded top-10 over all queries, divided by queries*10.

    python sift_eval.py --train 2000 --queries 300 --out report.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

SIFT = Path("/workspace/data/sift-128.hdf5")


def topk(distances, k=10):
    if distances.shape[1] <= k:
        return np.argsort(distances, axis=1)[:, :k]
    part = np.argpartition(distances, k, axis=1)[:, :k]
    order = np.argsort(np.take_along_axis(distances, part, axis=1), axis=1)
    return np.take_along_axis(part, order, axis=1)


def truth_topk(train, queries, k=10, chunk=50):
    out = np.empty((len(queries), k), dtype=np.int64)
    t = np.sum(train ** 2, axis=1)[None, :]
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        d = np.sum(block ** 2, axis=1)[:, None] + t - 2.0 * block @ train.T
        out[start:start + chunk] = topk(d, k)
    return out


def predicted_topk(decoded, queries, k=10, chunk=50):
    out = np.empty((len(queries), k), dtype=np.int64)
    t = np.sum(decoded ** 2, axis=1)[None, :]
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        d = np.sum(block ** 2, axis=1)[:, None] + t - 2.0 * block @ decoded.T
        out[start:start + chunk] = topk(d, k)
    return out


def corpus_hash(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--train", type=int, default=2000)
    ap.add_argument("--queries", type=int, default=300)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    import h5py
    import mycelium
    from experiments.lane_sweep import generate_specs

    with h5py.File(SIFT, "r") as f:
        train_all = np.asarray(f["train"][:], dtype=np.float64)
        test_all = np.asarray(f["test"][:], dtype=np.float64)
    rng = np.random.default_rng(args.seed)
    tr = rng.permutation(len(train_all))[: args.train]
    te = rng.permutation(len(test_all))[: args.queries]
    train, queries = train_all[tr], test_all[te]
    digest = corpus_hash(train, queries)
    truth = truth_topk(train, queries)

    lanes = []
    for spec in generate_specs(128):
        transform = spec.make_transform()
        fitted = transform.forward(train)
        q = transform.forward(queries)
        codec = spec.make_codec()
        t0 = time.perf_counter(); codec.fit(fitted); fit_ms = (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter(); codes = [codec.encode(v) for v in fitted]; enc_ms = (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter(); dec = np.asarray([codec.decode(c) for c in codes]); dec_ms = (time.perf_counter() - t0) * 1000
        mse = float(np.mean(np.sum((fitted - dec) ** 2, axis=1)))
        pred = predicted_topk(dec, q)
        hits = sum(len(set(pred[i]) & set(truth[i])) for i in range(len(queries)))
        lanes.append({
            "lane_id": spec.lane_id(), "bytes_per_code": int(codec.nbytes),
            "mse": round(mse, 8), "recall_at_10": round(hits / (len(queries) * 10), 6),
            "fit_ms": round(fit_ms, 2), "encode_ms": round(enc_ms, 2), "decode_ms": round(dec_ms, 2),
        })

    # Pareto fronts: (bytes, recall) and (bytes, mse)
    def front(key, better):
        pts = sorted(lanes, key=lambda r: (r["bytes_per_code"], better(r[key])))
        out, best = [], float("inf")
        for r in pts:
            v = better(r[key])
            if v < best - 1e-12:
                best = v; out.append(r["lane_id"])
        return out

    report = {
        "schema": "mycelium-lane-real-recall@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": getattr(mycelium, "__version__", "unknown"),
        "harness_version": "1",
        "corpus": {"source": "sift-128-euclidean", "train": args.train, "queries": args.queries,
                   "dim": 128, "seed": args.seed, "hash": digest,
                   "file_sha256_note": "subset of ann-benchmarks sift-128-euclidean.hdf5"},
        "lanes": lanes,
        "pareto_recall": front("recall_at_10", lambda v: -v),
        "pareto_mse": front("mse", lambda v: v),
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print("corpus", digest[:12], "lanes", len(lanes))
    print("recall front:", report["pareto_recall"])
    for r in sorted(lanes, key=lambda r: (r["bytes_per_code"], -r["recall_at_10"])):
        print(f"  {r['lane_id']:<24}{r['bytes_per_code']:>4}B rec {r['recall_at_10']:.4f} mse {r['mse']:.3e}")


if __name__ == "__main__":
    main()
