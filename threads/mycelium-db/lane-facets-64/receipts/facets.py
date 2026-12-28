"""Facet checks at 64D: query encoding, recall@k, malformed decode, scale."""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
)
KS = (1, 10, 100)


def digest(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def topk(distances, k):
    part = np.argpartition(distances, k, axis=1)[:, :k]
    return np.take_along_axis(
        part, np.argsort(np.take_along_axis(distances, part, axis=1), axis=1), axis=1
    )


def load_corpus(path, train_n, query_n, seed=7):
    import h5py
    from sklearn.decomposition import PCA

    with h5py.File(path, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)
    rng = np.random.default_rng(seed)
    train = train_all[rng.permutation(len(train_all))[:train_n]]
    queries = test_all[rng.permutation(len(test_all))[:query_n]]
    pca = PCA(n_components=64, random_state=seed).fit(train)
    return pca.transform(train), pca.transform(queries), Path(path).name


def truth_topk(base, queries, k, chunk=50):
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


def recall_chunked(base, queries, truth, k, chunk=50):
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


def fit_lane(spec, fitted):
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
    return codec, codes, decoded, fit_ms, encode_ms, decode_ms


def quality(name, train, queries, rows):
    for lane in LANES:
        spec = LaneSpec.from_lane_id(lane)
        transform = spec.make_transform()
        fitted = transform.forward(train)
        transformed_queries = transform.forward(queries)
        codec, codes, decoded, fit_ms, encode_ms, decode_ms = fit_lane(spec, fitted)
        truth = truth_topk(fitted, transformed_queries, max(KS))
        encoded_queries = np.asarray(
            [codec.decode(codec.encode(vector)) for vector in transformed_queries]
        )
        raw = {k: recall_chunked(decoded, transformed_queries, truth, k) for k in KS}
        enc = {k: recall_chunked(decoded, encoded_queries, truth, k) for k in KS}
        rows.append({
            "corpus": name,
            "lane": lane,
            "bytes_per_code": int(codec.nbytes),
            "fit_ms": round(fit_ms, 2),
            "encode_ms": round(encode_ms, 2),
            "decode_ms": round(decode_ms, 2),
            "recall_raw_query": raw,
            "recall_encoded_query": enc,
            "query_encoding_delta": {k: round(enc[k] - raw[k], 6) for k in KS},
        })


def malformed(lane):
    spec = LaneSpec.from_lane_id(lane)
    corpus = build_corpus(64, 64, clusters=8, seed=3301)
    codec = spec.make_codec()
    codec.fit(spec.make_transform().forward(corpus))
    nbytes = int(codec.nbytes)
    checks = {}
    for name, payload in {
        "empty": b"",
        "short": b"\x00" * (nbytes - 1),
        "long": b"\x00" * (nbytes + 1),
        "zeros": b"\x00" * nbytes,
        "ones": b"\xff" * nbytes,
    }.items():
        try:
            out = codec.decode(payload)
            checks[name] = {
                "raised": False,
                "finite": bool(np.all(np.isfinite(out))),
                "shape": list(np.asarray(out).shape),
            }
        except Exception as error:  # noqa: BLE001
            checks[name] = {"raised": True, "type": type(error).__name__}
    rng = np.random.default_rng(7)
    raised = 0
    nonfinite = 0
    for _ in range(200):
        payload = rng.integers(0, 256, size=nbytes, dtype=np.uint8).tobytes()
        try:
            out = codec.decode(payload)
            if not np.all(np.isfinite(out)):
                nonfinite += 1
        except Exception:  # noqa: BLE001
            raised += 1
    return {
        "lane": lane,
        "bytes_per_code": nbytes,
        "length_checks": checks,
        "random_codes": 200,
        "random_raised": raised,
        "random_nonfinite": nonfinite,
    }


def scale_pilot(rows):
    corpus = build_corpus(64, 101000, clusters=64, seed=3301)
    train, queries = corpus[:100000], corpus[100000:]
    for lane in LANES:
        spec = LaneSpec.from_lane_id(lane)
        transform = spec.make_transform()
        fitted = transform.forward(train)
        transformed_queries = transform.forward(queries)
        codec, codes, decoded, fit_ms, encode_ms, decode_ms = fit_lane(spec, fitted)
        started = time.perf_counter()
        truth = truth_topk(fitted, transformed_queries, 10)
        truth_ms = (time.perf_counter() - started) * 1000
        started = time.perf_counter()
        recall = recall_chunked(decoded, transformed_queries, truth, 10)
        search_ms = (time.perf_counter() - started) * 1000
        rows.append({
            "lane": lane,
            "bytes_per_code": int(codec.nbytes),
            "train": int(len(fitted)),
            "queries": int(len(transformed_queries)),
            "index_bytes": int(len(codes) * codec.nbytes),
            "fit_ms": round(fit_ms, 2),
            "encode_ms": round(encode_ms, 2),
            "decode_ms": round(decode_ms, 2),
            "truth_ms": round(truth_ms, 2),
            "search_ms": round(search_ms, 2),
            "recall_at_10": round(recall, 6),
        })


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sift", required=True)
    parser.add_argument("--mnist", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    quality_rows = []
    sift = load_corpus(args.sift, 10000, 1000)
    mnist = load_corpus(args.mnist, 5000, 500)
    quality("sift-pca64", sift[0], sift[1], quality_rows)
    quality("mnist-pca64", mnist[0], mnist[1], quality_rows)
    malformed_rows = [malformed(lane) for lane in LANES]
    scale_rows = []
    scale_pilot(scale_rows)

    report = {
        "schema": "mycelium-lane-facets@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": "0.5.1",
        "harness_version": "1",
        "lanes": list(LANES),
        "quality": quality_rows,
        "malformed": malformed_rows,
        "scale_pilot": scale_rows,
        "corpora": {
            "sift": {"source": sift[2], "hash": digest(sift[0], sift[1]), "dim": 64, "train": 10000, "queries": 1000},
            "mnist": {"source": mnist[2], "hash": digest(mnist[0], mnist[1]), "dim": 64, "train": 5000, "queries": 500},
            "scale": {"source": "build_corpus(64,101000,clusters=64,seed=3301)", "dim": 64, "train": 100000, "queries": 1000},
        },
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for row in quality_rows:
        print(
            f"{row['corpus']:<12}{row['lane']:<44}{row['bytes_per_code']:>3}B "
            f"qenc {row['query_encoding_delta'][10]:+.6f} "
            f"r@1 {row['recall_raw_query'][1]:.4f} r@100 {row['recall_raw_query'][100]:.4f}"
        )
    for row in malformed_rows:
        print("malformed", row["lane"], row["bytes_per_code"], row["length_checks"], "random", row["random_raised"], row["random_nonfinite"])
    for row in scale_rows:
        print("scale", row["lane"], row["bytes_per_code"], row["index_bytes"], row["fit_ms"], row["encode_ms"], row["decode_ms"], row["search_ms"], row["recall_at_10"])


if __name__ == "__main__":
    main()
