"""Native C D4 q8 ADC kernel versus the decoded float64 scan."""

from __future__ import annotations

import argparse
import ctypes
import json
import subprocess
import tempfile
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
    raw = np.frombuffer(b"".join(codes), dtype=np.uint8).reshape(len(codes), 64)

    with tempfile.TemporaryDirectory(prefix="mycelium-adc-") as directory:
        library_path = Path(directory) / "libadc.so"
        source = Path(__file__).with_name("adc_kernel.c")
        subprocess.run(
            ["gcc", "-O3", "-shared", "-fPIC", "-o", str(library_path), str(source)],
            check=True,
        )
        library = ctypes.CDLL(str(library_path))
        library.adc_scan.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
        ]
        out = np.empty((len(query_vectors), len(codes)), dtype=np.float32)
        started = time.perf_counter()
        library.adc_scan(
            raw.ctypes.data, codec.center.ctypes.data, codec.scale.ctypes.data,
            query_vectors.ctypes.data, len(codes), len(query_vectors), out.ctypes.data,
        )
        native_ms = (time.perf_counter() - started) * 1000

    started = time.perf_counter()
    decoded_distances = (
        np.sum(query_vectors ** 2, axis=1)[:, None]
        + np.sum(decoded ** 2, axis=1)[None, :]
        - 2.0 * query_vectors @ decoded.T
    )
    decoded_ms = (time.perf_counter() - started) * 1000
    truth = [topk(((fitted - query) ** 2).sum(axis=1)) for query in query_vectors]
    native_top = [topk(out[row]) for row in range(len(query_vectors))]
    decoded_top = [topk(decoded_distances[row]) for row in range(len(query_vectors))]

    def recall(predicted):
        hits = sum(len(set(predicted[i]) & set(truth[i])) for i in range(len(truth)))
        return hits / (len(truth) * 10)

    report = {
        "schema": "mycelium-lane-adc-native@1",
        "corpus": {"source": Path(args.sift).name, "train": args.train, "queries": args.queries, "dim": 64, "seed": 7},
        "lane": spec.lane_id(),
        "bytes_per_code": int(codec.nbytes),
        "codes": int(len(codes)),
        "native_ms": round(native_ms, 2),
        "decoded_ms": round(decoded_ms, 2),
        "native_over_decoded": round(native_ms / decoded_ms, 3),
        "native_recall_at_10": round(recall(native_top), 6),
        "decoded_recall_at_10": round(recall(decoded_top), 6),
        "max_distance_delta": float(np.max(np.abs(out[0] - decoded_distances[0]))),
        "bytes_read_native": int(len(codes) * codec.nbytes),
        "bytes_read_decoded": int(len(codes) * 64 * 8),
        "compiler": subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0],
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
