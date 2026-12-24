"""Real-corpus lane recall for any ann-benchmarks HDF5, optional PCA/normalise.

Same recall@10 definition as experiments.lane_real.evaluate_spec: hits between the true
top-10 (original vectors) and the decoded top-10 (codec-decoded), over all queries.

    python real_eval.py --hdf5 sift-128.hdf5 --train 10000 --queries 1000 --out out.json
    python real_eval.py --hdf5 mnist-784.hdf5 --pca 128 --train 5000 --queries 500 --out out.json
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


def _topk_block(base, queries, k=10, chunk=50):
    out = np.empty((len(queries), k), dtype=np.int64)
    t = np.sum(base ** 2, axis=1)[None, :]
    for start in range(0, len(queries), chunk):
        block = queries[start:start + chunk]
        d = np.sum(block ** 2, axis=1)[:, None] + t - 2.0 * block @ base.T
        out[start:start + chunk] = topk(d, k)
    return out


def corpus_hash(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--hdf5", required=True)
    ap.add_argument("--pca", type=int, default=0)
    ap.add_argument("--normalize", action="store_true")
    ap.add_argument("--train", type=int, default=2000)
    ap.add_argument("--queries", type=int, default=300)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    import h5py
    import mycelium
    from experiments.lane_sweep import generate_specs

    with h5py.File(args.hdf5, "r") as f:
        train_all = np.asarray(f["train"][:], dtype=np.float64)
        test_all = np.asarray(f["test"][:], dtype=np.float64)
    rng = np.random.default_rng(args.seed)
    tr = rng.permutation(len(train_all))[: args.train]
    te = rng.permutation(len(test_all))[: args.queries]
    train, queries = train_all[tr], test_all[te]

    if args.pca:
        from sklearn.decomposition import PCA
        pca = PCA(n_components=args.pca, random_state=args.seed).fit(train)
        train = pca.transform(train)
        queries = pca.transform(queries)
        explained = float(pca.explained_variance_ratio_.sum())
    else:
        explained = None
    if args.normalize:
        train = train / np.maximum(np.linalg.norm(train, axis=1, keepdims=True), 1e-12)
        queries = queries / np.maximum(np.linalg.norm(queries, axis=1, keepdims=True), 1e-12)

    dim = train.shape[1]
    digest = corpus_hash(train, queries)
    truth = _topk_block(train, queries)

    lanes = []
    for spec in generate_specs(dim):
        transform = spec.make_transform()
        fitted = transform.forward(train)
        q = transform.forward(queries)
        codec = spec.make_codec()
        t0 = time.perf_counter(); codec.fit(fitted); fit_ms = (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter(); codes = [codec.encode(v) for v in fitted]; enc_ms = (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter(); dec = np.asarray([codec.decode(c) for c in codes]); dec_ms = (time.perf_counter() - t0) * 1000
        mse = float(np.mean(np.sum((fitted - dec) ** 2, axis=1)))
        pred = _topk_block(dec, q)
        hits = sum(len(set(pred[i]) & set(truth[i])) for i in range(len(queries)))
        lanes.append({"lane_id": spec.lane_id(), "bytes_per_code": int(codec.nbytes),
                      "mse": round(mse, 8), "recall_at_10": round(hits / (len(queries) * 10), 6),
                      "fit_ms": round(fit_ms, 2), "encode_ms": round(enc_ms, 2), "decode_ms": round(dec_ms, 2)})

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
        "corpus": {"source": Path(args.hdf5).name, "train": args.train, "queries": args.queries,
                   "dim": int(dim), "seed": args.seed, "hash": digest,
                   "pca": args.pca, "pca_explained_variance": explained, "normalized": args.normalize},
        "lanes": lanes, "pareto_recall": front("recall_at_10", lambda v: -v),
        "pareto_mse": front("mse", lambda v: v),
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print("corpus", digest[:12], "dim", dim, "lanes", len(lanes))
    for r in sorted(lanes, key=lambda r: (r["bytes_per_code"], -r["recall_at_10"])):
        print(f"  {r['lane_id']:<26}{r['bytes_per_code']:>4}B rec {r['recall_at_10']:.4f} mse {r['mse']:.3e}")


if __name__ == "__main__":
    main()
