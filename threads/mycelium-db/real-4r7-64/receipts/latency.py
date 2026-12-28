"""Repeated encode/decode latency for selected 64D lanes.

Pins the process to one CPU when `taskset` is available, fixes BLAS/OpenMP thread counts to
one, warms the codec, and reports the median and 95th percentile over repeated full passes.
This is a local tie-break, not a cross-machine benchmark. No network.

    taskset -c 0 python latency.py --lanes e8.v1.d64.b8.q6.r5,e8.v1.d64.b8.q4.r7 \
        --vectors 10000 --reps 9 --out latency.json
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
import time
from pathlib import Path

import numpy as np


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mycelium", default="/workspace/mycelium")
    parser.add_argument("--lanes", required=True)
    parser.add_argument("--dim", type=int, default=64)
    parser.add_argument("--vectors", type=int, default=10000)
    parser.add_argument("--queries", type=int, default=200)
    parser.add_argument("--reps", type=int, default=9)
    parser.add_argument("--seed", type=int, default=20261228)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    import sys

    if args.mycelium not in sys.path:
        sys.path.insert(0, args.mycelium)
    from mycelium.store.lane_spec import LaneSpec

    rng = np.random.default_rng(args.seed)
    train = rng.normal(size=(args.vectors, args.dim))
    queries = rng.normal(size=(args.queries, args.dim))
    specs = [
        LaneSpec.from_lane_id(lane) for lane in args.lanes.split(",") if lane
    ]
    receipts = []
    for spec in specs:
        codec = spec.make_codec()
        codec.fit(train)
        warm = [codec.encode(vector) for vector in train[:256]]
        [codec.decode(code) for code in warm]

        encode_times = []
        decode_times = []
        codes = []
        for _ in range(args.reps):
            started = time.perf_counter_ns()
            codes = [codec.encode(vector) for vector in train]
            encode_times.append((time.perf_counter_ns() - started) / 1e6)
            started = time.perf_counter_ns()
            [codec.decode(code) for code in codes]
            decode_times.append((time.perf_counter_ns() - started) / 1e6)

        decoded = np.asarray([codec.decode(code) for code in codes])
        search_times = []
        for _ in range(args.reps):
            started = time.perf_counter_ns()
            for query in queries:
                distances = np.sum((decoded - query) ** 2, axis=1)
                np.argpartition(distances, 10)[:10]
            search_times.append((time.perf_counter_ns() - started) / 1e6)

        def summary(values, count):
            ordered = sorted(values)
            return {
                "median_ms": round(statistics.median(values), 3),
                "p95_ms": round(ordered[min(len(ordered) - 1, int(0.95 * len(ordered)))], 3),
                "min_ms": round(min(values), 3),
                "median_us_per_vector": round(statistics.median(values) * 1000 / count, 3),
                "all_ms": [round(value, 3) for value in values],
            }

        receipts.append(
            {
                "lane_id": spec.lane_id(),
                "bytes_per_code": int(codec.nbytes),
                "encode": summary(encode_times, len(train)),
                "decode": summary(decode_times, len(train)),
                "flat_search": summary(search_times, len(queries)),
            }
        )

    report = {
        "schema": "mycelium-lane-latency@1",
        "config": {
            "vectors": args.vectors,
            "queries": args.queries,
            "dim": args.dim,
            "reps": args.reps,
            "seed": args.seed,
            "cpu_affinity": sorted(os.sched_getaffinity(0)),
            "openmp_threads": os.environ.get("OMP_NUM_THREADS"),
            "openblas_threads": os.environ.get("OPENBLAS_NUM_THREADS"),
        },
        "lanes": receipts,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
