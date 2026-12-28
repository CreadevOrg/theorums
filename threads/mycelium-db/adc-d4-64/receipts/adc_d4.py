"""D4 q8 code-domain (ADC) scan versus decoded-float scan at 64D."""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

import numpy as np

from mycelium.store.lane_spec import LaneSpec


def topk(distances, k=10):
    part = np.argpartition(distances, k)[:k]
    return part[np.argsort(distances[part])]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sift", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--train", type=int, default=10000)
    parser.add_argument("--queries", type=int, default=1000)
    args = parser.parse_args()

    import h5py
    from sklearn.decomposition import PCA

    with h5py.File(args.sift, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)
    rng = np.random.default_rng(7)
    train = train_all[rng.permutation(len(train_all))[: args.train]]
    queries = test_all[rng.permutation(len(test_all))[: args.queries]]
    pca = PCA(n_components=64, random_state=7).fit(train)
    train, queries = pca.transform(train), pca.transform(queries)

    spec = LaneSpec.from_lane_id("d4.v1.d64.b4.q8.t1-hadamard-s123")
    transform = spec.make_transform()
    fitted = transform.forward(train)
    query_vectors = transform.forward(queries)
    codec = spec.make_codec()
    codec.fit(fitted)
    codes = [codec.encode(vector) for vector in fitted]
    decoded = np.asarray([codec.decode(code) for code in codes])

    raw = (
        np.frombuffer(b"".join(codes), dtype=np.uint8)
        .reshape(len(codes), codec.n_blocks, 4)
        .astype(np.int16)
        - codec.offset
    )
    raw_index = raw + codec.offset
    offsets = np.arange(4)[None, None, :]
    blocks = np.arange(codec.n_blocks)[None, :, None]
    units = np.arange(256)[None, None, :]

    def adc_distances(query):
        values = (
            (units - codec.offset) * codec.scale[:, None, None]
            + codec.center[:, :, None]
        )
        table = (query.reshape(codec.n_blocks, 4)[:, :, None] - values) ** 2
        return table[blocks, offsets, raw_index].sum(axis=(1, 2))

    def decoded_distances(query):
        return ((decoded - query) ** 2).sum(axis=1)

    started = time.perf_counter()
    adc_top = [topk(adc_distances(query)) for query in query_vectors]
    adc_ms = (time.perf_counter() - started) * 1000
    started = time.perf_counter()
    decoded_top = [topk(decoded_distances(query)) for query in query_vectors]
    decoded_ms = (time.perf_counter() - started) * 1000

    truth = [topk(((fitted - query) ** 2).sum(axis=1)) for query in query_vectors]

    def recall(predicted):
        hits = sum(len(set(predicted[i]) & set(truth[i])) for i in range(len(truth)))
        return hits / (len(truth) * 10)

    first = adc_distances(query_vectors[0])
    first_decoded = decoded_distances(query_vectors[0])
    report = {
        "schema": "mycelium-lane-adc@1",
        "corpus": {
            "source": Path(args.sift).name,
            "train": args.train,
            "queries": args.queries,
            "dim": 64,
            "seed": 7,
        },
        "lane": spec.lane_id(),
        "bytes_per_code": int(codec.nbytes),
        "codes": int(len(codes)),
        "adc_ms": round(adc_ms, 2),
        "decoded_ms": round(decoded_ms, 2),
        "adc_over_decoded": round(adc_ms / decoded_ms, 3),
        "adc_recall_at_10": round(recall(adc_top), 6),
        "decoded_recall_at_10": round(recall(decoded_top), 6),
        "max_distance_delta": float(np.max(np.abs(first - first_decoded))),
        "bytes_read_adc": int(len(codes) * codec.nbytes),
        "bytes_read_decoded": int(len(codes) * 64 * 8),
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
