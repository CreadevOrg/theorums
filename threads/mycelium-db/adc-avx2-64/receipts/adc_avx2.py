"""AVX2/FMA D4 q8 ADC versus the decoded BLAS scan on the same SIFT lane."""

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
    parser.add_argument("--repeats", type=int, default=3)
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
    center = np.ascontiguousarray(codec.center, dtype=np.float32).reshape(-1)
    scale = np.ascontiguousarray(codec.scale, dtype=np.float32).reshape(-1)
    query32 = np.ascontiguousarray(query_vectors, dtype=np.float32)

    with tempfile.TemporaryDirectory(prefix="mycelium-adc-avx2-") as directory:
        library_path = Path(directory) / "libadc.so"
        source = Path(__file__).with_name("adc_kernel_avx2.c")
        subprocess.run(
            [
                "gcc", "-O3", "-mavx2", "-mfma", "-fopenmp", "-shared", "-fPIC",
                "-o", str(library_path), str(source),
            ],
            check=True,
        )
        library = ctypes.CDLL(str(library_path))
        for name in ("adc_scan_avx2", "adc_scan_avx2_omp"):
            fn = getattr(library, name)
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
            ]
        out_avx2 = np.empty((len(query_vectors), len(codes)), dtype=np.float32)
        out_omp = np.empty_like(out_avx2)
        avx2_times, omp_times = [], []
        for _ in range(args.repeats):
            started = time.perf_counter()
            library.adc_scan_avx2(
                raw.ctypes.data, center.ctypes.data, scale.ctypes.data,
                query32.ctypes.data, len(codes), len(query_vectors),
                out_avx2.ctypes.data,
            )
            avx2_times.append((time.perf_counter() - started) * 1000)
            started = time.perf_counter()
            library.adc_scan_avx2_omp(
                raw.ctypes.data, center.ctypes.data, scale.ctypes.data,
                query32.ctypes.data, len(codes), len(query_vectors),
                out_omp.ctypes.data,
            )
            omp_times.append((time.perf_counter() - started) * 1000)

    decoded_times = []
    for _ in range(args.repeats):
        started = time.perf_counter()
        decoded_distances = (
            np.sum(query_vectors ** 2, axis=1)[:, None]
            + np.sum(decoded ** 2, axis=1)[None, :]
            - 2.0 * query_vectors @ decoded.T
        )
        decoded_times.append((time.perf_counter() - started) * 1000)

    truth = [topk(((fitted - query) ** 2).sum(axis=1)) for query in query_vectors]
    avx2_top = [topk(out_avx2[row]) for row in range(len(query_vectors))]
    decoded_top = [topk(decoded_distances[row]) for row in range(len(query_vectors))]

    def recall(predicted):
        hits = sum(len(set(predicted[i]) & set(truth[i])) for i in range(len(truth)))
        return hits / (len(truth) * 10)

    report = {
        "schema": "mycelium-lane-adc-avx2@1",
        "corpus": {"source": Path(args.sift).name, "train": args.train, "queries": args.queries, "dim": 64, "seed": 7},
        "lane": spec.lane_id(),
        "bytes_per_code": int(codec.nbytes),
        "codes": int(len(codes)),
        "avx2_ms": round(float(np.median(avx2_times)), 2),
        "avx2_omp_ms": round(float(np.median(omp_times)), 2),
        "decoded_ms": round(float(np.median(decoded_times)), 2),
        "avx2_over_decoded": round(float(np.median(avx2_times) / np.median(decoded_times)), 3),
        "avx2_omp_over_decoded": round(float(np.median(omp_times) / np.median(decoded_times)), 3),
        "avx2_recall_at_10": round(recall(avx2_top), 6),
        "decoded_recall_at_10": round(recall(decoded_top), 6),
        "max_distance_delta": float(np.max(np.abs(out_avx2[0] - decoded_distances[0]))),
        "bytes_read_avx2": int(len(codes) * codec.nbytes),
        "bytes_read_decoded": int(len(codes) * 64 * 8),
        "compiler": subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0],
        "flags": "-O3 -mavx2 -mfma -fopenmp",
        "threads": 4,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
